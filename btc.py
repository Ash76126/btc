# BTC paper account, one check. Paper only: public prices, no login, no key, no order. Python standard library only.
# Rebuilds every trade since the start from closed candles, so a late, missed or repeated check changes nothing.
import sys,json,time,io,csv,zipfile,datetime as dt,urllib.request as U,urllib.error
from math import sqrt,floor
from email.utils import parsedate_to_datetime
from concurrent.futures import ThreadPoolExecutor
H1,H4,D1=3600,14400,86400
utc=lambda *a:int(dt.datetime(*a,tzinfo=dt.timezone.utc).timestamp())
START,MONEY,DAY0,FOUR0,ZONE=utc(2026,12,30),2000.,utc(2026,1,1),utc(2026,9,1),19800   # ZONE: clock of the messages, seconds before UTC
MARKS=((30,1800),(60,2200))                         # after 30 closed trades: stop below this; after 60: talk about real money only above this
FEE,SLIP,MAXLEV=.00045,.0003,2.                     # taker fee, slippage per side, all positions together at most 2x
BOOKS=('m5','m10','m20','q','a5','a10','a20','c')
NAME=dict(m5='Breakout mix 5 days',m10='Breakout mix 10 days',m20='Breakout mix 20 days',q='Quiet Breakout',a5='Added to winner 5 days',a10='Added to winner 10 days',a20='Added to winner 20 days',c='Crowd is wrong')
WHY=dict(sl='SL hit',entry='SL at entry',time='3 days over',first='left with its first trade')
RISK={'m':(.005,.0025),'q':(.015,.015),'a':(.005,.005),'c':(.005,.005)}   # part of the account at risk, long and short
TRAIL={'m5':3,'m10':5,'m20':10}
API='https://api.hyperliquid.xyz/info'
FILES='https://s3-ap-northeast-1.amazonaws.com/data.binance.vision/data/futures/um/daily/metrics/BTCUSDT/BTCUSDT-metrics-'
# ---------- the rules ----------
def atr(K,n=14):
    r=[None]*len(K); s=0.
    for i in range(1,len(K)):
        p=K[i-1][4]; tr=max(K[i][2]-K[i][3],abs(K[i][2]-p),abs(K[i][3]-p))
        if i<=n:
            s+=tr
            if i==n: r[i]=s/n
        else: r[i]=(r[i-1]*(n-1)+tr)/n
    return r
def rank(w):                                        # place of the last value among all values, 0 to 1 (ties: middle place)
    v=w[-1]; a=b=0
    for x in w: a+=x<v; b+=x==v
    return (a+(b+1)/2)/len(w)
def quiet(F):                                       # band width of 20 candles in the lowest 20% of 120 candles, in one of the last 3
    C=[k[4] for k in F]; x=[None]*len(C); q=[False]*len(C)
    for i in range(19,len(C)):
        w=C[i-19:i+1]; m=sum(w)/20; x[i]=sqrt(sum((c-m)*(c-m) for c in w)/20)/m
        if i>=138: q[i]=rank(x[i-119:i+1])<=.2
    return [any(q[max(0,i-2):i+1]) for i in range(len(C))]
def simulate(D,F,H,fund,crowd,start,cash):
    # D,F,H: closed day, 4h and 1h candles [time,open,high,low,close]; fund {hour: rate}; crowd {hour: rank 0..1}
    aD,aF,qF=atr(D),atr(F),quiet(F); iD={k[0]:i for i,k in enumerate(D)}; iF={k[0]:i for i,k in enumerate(F)}
    P={}; O={}; T=[]; E=[]; low=peak=cash; worst=0.; num=0; st=dict(cash=cash)
    hi=lambda K,i,n: max(k[2] for k in K[i-n+1:i+1]); lo=lambda K,i,n: min(k[3] for k in K[i-n+1:i+1])
    def eq(p): return st['cash']+sum(x['u']*x['side']*(p-x['ep']) for x in P.values())
    def day(t):                                     # last closed day at time t
        return iD[t//D1*D1-D1]
    def side(t): i=day(t); c=D[i][4]; m=sum(k[4] for k in D[i-49:i+1])/50; return 1 if c>m else -1 if c<m else 0
    def funding(t):                                 # average of the last 3 days in % a year
        v=[fund[x] for x in range(t-3*D1+H1,t+1,H1) if x in fund]; return sum(v)/len(v)*876000 if len(v)>35 else None
    def allowed(t,s): f=funding(t); return f is None or (f<15 if s>0 else f>5)
    def enter(b,s,p,dist,t):
        nonlocal num
        w=RISK[b[0]][s<0]; ep=p*(1+SLIP*s); e=eq(p); room=MAXLEV*e-sum(x['u'] for x in P.values())*p; u=min(e*w/dist,room/ep) if room>0 and e>0 else 0.
        u=floor(u*1e5+1e-6)/1e5 if u*ep>=10 else 0.
        f=FEE*u*ep; st['cash']-=f; num+=1; P[b]=dict(book=b,side=s,ep=ep,dist=dist,sl=ep-s*dist,sl0=ep-s*dist,u=u,t=t,hit=False,be=False,pnl=-f,add=False,n=num); O.pop(b,None)
    def leave(b,p,t,why):
        x=P.pop(b); xp=p*(1-SLIP*x['side']); g=x['u']*x['side']*(xp-x['ep']); f=FEE*x['u']*xp; st['cash']+=g-f; x['pnl']+=g-f; T.append(dict(x,xp=xp,t2=t,why=why))
        a='a'+b[1:]
        if b[0]=='m' and a in P: leave(a,p,t,'first')
    def triggers(d):                                # what waits above (d=1) or below (d=-1): (level, order of work, book)
        r=[]
        for b in BOOKS:
            x=P.get(b)
            if x:
                if x['side']==-d: r.append((x['sl'],0,b))
                else:
                    if not x['hit']: r.append((x['ep']+d*2*x['dist'],1,b))
                    if b[0]=='m' and not x['add']: r.append((x['ep']+d*x['dist'],3,b))
            elif b in O and O[b][0]==d: r.append((O[b][1],2,b))
        return r
    def fire(g,p,t):
        l,k,b=g
        if k==0: leave(b,p,t,'entry' if P[b]['be'] and P[b]['sl']==P[b]['ep'] else 'sl')
        elif k==1: P[b]['hit']=True
        elif k==2: s,_,dist=O[b]; enter(b,s,p,dist,t)
        else: P[b]['add']=True; enter('a'+b[1:],P[b]['side'],p,P[b]['dist'],t)
    for t,o,h,l,c in H:
        if t<start: continue
        if t in fund:
            for x in P.values(): f=x['u']*o*fund[t]*x['side']; st['cash']-=f; x['pnl']-=f
        if t%H4==0:
            for x in P.values():
                if x['hit'] and (x['ep']-x['sl'])*x['side']>0: x['sl']=x['ep']; x['be']=True
            i=iF[t-H4]; x=P.get('q'); O.pop('q',None)
            if x: n=lo(F,i,5) if x['side']>0 else hi(F,i,5); x['sl']=max(x['sl'],n) if x['side']>0 else min(x['sl'],n)
            elif qF[i]:
                s=side(t)
                if s and allowed(t,s): O['q']=(s,hi(F,i,10) if s>0 else lo(F,i,10),2*aF[i])
        if t%D1==0:
            i=day(t); s=side(t); ok=s and allowed(t,s)
            for b in ('m5','m10','m20'):
                x=P.get(b); O.pop(b,None); k=TRAIL[b]; N=int(b[1:])
                if x: n=lo(D,i,k) if x['side']>0 else hi(D,i,k); x['sl']=max(x['sl'],n) if x['side']>0 else min(x['sl'],n)
                elif ok: O[b]=(s,hi(D,i,N) if s>0 else lo(D,i,N),aD[i])
        x=P.get('c'); r=crowd.get(t)
        if x:
            if t-x['t']>=72*H1: leave('c',o,t,'time')
        elif r is not None:
            s=side(t)
            if s>0 and r<=.05 or s<0 and r>=.95: enter('c',s,o,aD[day(t)],t)
        while 1:                                    # already passed at the open: at the open price, SL first
            g=[z for z in triggers(1) if z[0]<=o]+[z for z in triggers(-1) if z[0]>=o]
            if not g: break
            fire(min(g,key=lambda z:(z[1],BOOKS.index(z[2]))),o,t)
        p=o                                         # path inside the hour: rising hour = first low, then high
        for q in ((l,h,c) if c>=o else (h,l,c)):
            while p!=q:
                d=1 if q>p else -1; g=[z for z in triggers(d) if (z[0]-p)*d>=0 and (q-z[0])*d>=0]
                if not g: break
                z=min(g,key=lambda z:((z[0]-p)*d,z[1],BOOKS.index(z[2]))); p=z[0]; fire(z,p,t)
            p=q
        e=eq(c); w=min(eq(l),eq(h)); peak=max(peak,e); worst=max(worst,1-w/peak); low=min(low,w); E.append((t+H1,e))
    return dict(P=P,O=O,T=T,E=E,cash=st['cash'],worst=worst,low=low,side=side,funding=funding,allowed=allowed)
# ---------- public data ----------
def web(url,body=None):                             # (content, time of the file); None = not there
    for i in range(5):
        try:
            r=U.urlopen(U.Request(url,json.dumps(body).encode() if body else None,{'Content-Type':'application/json','User-Agent':'Mozilla/5.0'}),timeout=25); m=r.headers.get('Last-Modified'); return r.read(),int(parsedate_to_datetime(m).timestamp()) if m else 0
        except urllib.error.HTTPError as e:
            if e.code==404: return None
            err=e
        except Exception as e: err=e
        if i<4: time.sleep(1+3*i)
    raise err
def candles(tf,n,first,now):
    K=[[k['t']//1000]+[float(k[x]) for x in 'ohlc'] for k in json.loads(web(API,dict(type='candleSnapshot',req=dict(coin='BTC',interval=tf,startTime=first*1000,endTime=now*1000+60000)))[0])]
    if not K or K[0][0]>first: raise ValueError('the price history is too short')
    for i,(t,o,h,l,c) in enumerate(K):
        if not (l>0 and h>=max(o,c) and l<=min(o,c)): raise ValueError('an impossible price came in')
        if i and (t-K[i-1][0]!=n or abs(c/K[i-1][4]-1)>.4): raise ValueError('a candle is missing')
    shut=[k for k in K if k[0]+n<=now]; run=[k for k in K if k[0]+n>now]
    if not shut or shut[-1][0]!=now//n*n-n: raise ValueError('the newest candle is not there yet')
    return shut,run
def funding(now):
    f={}
    for s in range(START-3*D1-H1,now+1,500*H1):
        for x in json.loads(web(API,dict(type='fundingHistory',coin='BTC',startTime=s*1000,endTime=min(s+500*H1,now+60)*1000-1))[0]): f[x['time']//3600000*H1]=float(x['fundingRate'])
    if now//H1*H1 not in f: raise ValueError('the newest funding rate is not there yet')
    return f
def ratio(t):                                       # long/short account ratio of one finished day, 24 hourly values
    r=web(FILES+f'{dt.datetime.fromtimestamp(t,dt.timezone.utc):%Y-%m-%d}.zip')
    if not r: return None
    z=zipfile.ZipFile(io.BytesIO(r[0])); v=[None]*24; m=[-1]*24
    for x in csv.DictReader(io.StringIO(z.read(z.namelist()[0]).decode())):
        s=x['create_time']; u=int(s)//1000 if s.isdigit() else int(dt.datetime.fromisoformat(s+'+00:00').timestamp()); k=min(23,max(0,-((t-u)//H1)-1))
        try: y=float(x['count_long_short_ratio'])
        except ValueError: continue
        if t<=u<t+D1 and y>0 and u>m[k]: m[k]=u; v[k]=y
    return r[1],v
def crowd(now):                                     # hour of the order -> place of the last ratio among 30 days; a late file = order at the next 4-hour candle
    days=range(START//D1*D1-31*D1,now//D1*D1,D1)
    with ThreadPoolExecutor(8) as ex: R=dict(zip(days,ex.map(ratio,days)))
    r={}
    for d in days:
        x=R[d]; w=[y for q in range(d-29*D1,d+1,D1) if R.get(q) for y in R[q][1] if y is not None]
        if d<START//D1*D1-D1 or not x or x[1][23] is None or len(w)<360: continue
        t8=d+D1+8*H1; r[t8 if x[0]<=t8 or x[0]>t8+D1 else -(-(x[0]+300)//H4)*H4]=rank(w)
    return r
# ---------- one check ----------
def check(now):
    H,run=candles('1h',H1,min(START,now//H1*H1-2*H1),now); D,_=candles('1d',D1,DAY0,now); F,_=candles('4h',H4,FOUR0,now)
    if H[0][0]>START: raise ValueError('the start of the account is older than the price history')
    S=simulate(D,F,H+run,funding(now),crowd(now),START,MONEY); p=(run or H)[-1][4]; slot=now//H4*H4; since=slot-H4
    at=lambda t:f"{dt.datetime.fromtimestamp(t+ZONE,dt.timezone.utc):%d %b %H:%M}"; usd=lambda x,s='':f"{'-' if x<0 else s}${abs(x):,.2f}"; way=lambda x:'LONG' if x['side']>0 else 'SHORT'
    P=[S['P'][b] for b in BOOKS if b in S['P'] and S['P'][b]['u']>0]; T=[x for x in S['T'] if x['u']>0]; E=S['cash']+sum(x['u']*x['side']*(p-x['ep']) for x in P); ev=[]
    for x in P+T:                                   # a trade that opens or ends exactly at a candle start belongs to the check right after it
        t=x['t']-(x['book']=='c')
        if since<=t<slot: ev.append((t,0,x['n'],f"Paper {way(x)} opened: {NAME[x['book']]}, {usd(x['u']*x['ep'])} at {x['ep']:,.0f}, SL {x['sl0']:,.0f}"))
    for x in T:
        t=x['t2']-(x['why']=='time')
        if since<=t<slot: ev.append((t,1,x['n'],f"Paper {way(x)} closed: {NAME[x['book']]}, {WHY[x['why']]} at {x['xp']:,.0f}, {usd(x['pnl'],'+')}"))
    ev=[z[3] for z in sorted(ev)]; push=[]
    for z in ev:
        if push and len(push[-1]+z)<186: push[-1]+=' | '+z
        else: push.append(z)
    text=[f'**{z}**' for z in ev] or ['**The paper account starts at '+at(START)+'.**' if now<START else f'**No new trade between {at(since)} and {at(slot)}.**']
    text.append(f"Account {usd(E)} ({usd(E-MONEY,'+')} since the start). Bitcoin {p:,.0f}.")
    text+=[f"Open: {way(x)} {NAME[x['book']]}, {x['ep']:,.0f}, now {usd(x['u']*x['side']*(p-x['ep']),'+')}, SL {x['sl']:,.0f}{' (entry)' if x['be'] and x['sl']==x['ep'] else ''}." for x in P]
    O=[(b,)+S['O'][b] for b in BOOKS if b in S['O']]+[('a'+x['book'][1:],x['side'],x['ep']+x['side']*x['dist'],0) for x in P if x['book'][0]=='m' and not x['add']]
    if now>=START: text.append('Waiting: '+'; '.join(f"{'buy above' if s>0 else 'sell below'} {l:,.0f} ({NAME[b]})" for b,s,l,_ in sorted(O,key=lambda z:abs(z[2]-p)))+'.' if O else 'No order is waiting now.')
    n=len(T); k,m=MARKS[n>=30]; text.append(f"Closed trades: {n}"+(f", won {sum(x['pnl']>0 for x in T)/n*100:.0f}%" if n else '')+f". Next look at the result after {k} trades.")
    if n>=30 and n<60 and E<MARKS[0][1]: text.append(f'The account is below the stop mark of ${MARKS[0][1]:,.0f}.')
    if now-START>190*D1: text.append('Note: the price history of 208 days ends soon. The account needs a new start point.')
    return push,text+[f'Next check {at(slot+H4)}.']
if __name__=='__main__':
    for i in range(5):
        try: push,text=check(int(time.time())); break
        except Exception as e: push,text=['ERROR'],[f'{type(e).__name__}: {e}']
        if i<4: time.sleep(20)
    for x in push or ['none']: print('PUSH: '+x)
    print('\n'.join(text))
