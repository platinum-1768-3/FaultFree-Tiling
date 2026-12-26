"""論文の表・図のデータ。表の長方形が盤面をちょうど覆うこと、切れ目がないこと、
証明で述べた「どの線をどの長方形がまたぐか」が正しいことを検査し、TikZ の図を書き出す。
検査は assert を使わず、失敗したら例外で止まる。"""
import sys, itertools, os
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
FIGS=os.path.join(os.path.dirname(os.path.abspath(__file__)),'figs')+os.sep   # 書き出す先は、実行したフォルダによらない
from math import gcd
sys.setrecursionlimit(10000)
class Bad(Exception): pass
def need(c,*m):
    if not c: raise Bad(m)
def dims(a,b,t): return (a,b) if t=='A' else (b,a)      # (横, 縦)
# 各基本形: 名前 -> (盤面(縦,横), [(記号, 型, 列範囲, 行範囲)])
def D(a,b,k=3,s=0):        # 論文の P1-P11 (s = 0 のとき P5 は空なので省く)
    c=a*b; n=c+a+b+a*s; q=(k-1)*c
    R=[('1','A',(0,a),(0,c)),('2','B',(a,a+b),(0,c)),('3','A',(a+b,n),(0,b)),
     ('4','B',(a+b,a+c),(b,b+c)),('5','A',(a+c,n-b),(b,b+c)),('6','B',(n-b,n),(b,b+c)),
     ('7','B',(0,b),(c,k*c)),('8','A',(b,a+b),(c,c+b)),('9','B',(b,b+c),(c+b,q+b)),
     ('10','A',(b+c,n),(c+b,q+b)),('11','A',(b,n),(q+b,k*c))]
    return (k*c,n),[r for r in R if r[2][0]<r[2][1]]
def E(a,b,s=0):            # 論文の Q1-Q11 (s = 0 のとき Q3 は空なので省く)
    c=a*b; m=2*c+a+a*s
    R=[('1','A',(0,c),(a,c+a)),('2','A',(b,c+b),(c+a,2*c+a-b)),('3','B',(b,c+b),(2*c+a-b,m-b)),
     ('4','A',(b,c+b),(m-b,m)),('5','A',(c,2*c),(0,c)),('6','A',(c+b,2*c+b),(c,2*c)),
     ('7','B',(0,c),(0,a)),('8','B',(2*c,2*c+b),(0,c)),('9','B',(0,b),(c+a,m)),
     ('10','B',(c+b,2*c+b),(2*c,m)),('11','B',(c,c+b),(c,c+a))]
    return (m,2*c+b),[r for r in R if r[3][0]<r[3][1]]
def rot(m,n,half):    # 180 度回した長方形
    return [(l+"'",t,(n-x1,n-x0),(m-y1,m-y0)) for l,t,(x0,x1),(y0,y1) in half]
def F1(b,e):          # R1-R5, 中央の R6, R1'-R5'
    m,n=3*b,2*b+e
    half=[('1','A',(0,e),(0,b)),('2','A',(b+e,2*b+e),(b-1,2*b-1)),('3','B',(e,2*b+e),(0,b-1)),
     ('4','B',(e,b+e),(b-1,b)),('5','B',(0,b),(b,b+1))]
    return (m,n),half+[('6','A',(b,b+e),(b,2*b))]+rot(m,n,half)
def F2(b):            # S1-S6, 中央の S7, S1'-S6'
    m=n=3*b
    half=[('1','A',(0,b-1),(0,b)),('2','A',(2*b-1,2*b),(0,2*b)),('3','A',(2*b,3*b),(b-1,2*b-1)),
     ('4','B',(b-1,2*b-1),(0,b)),('5','B',(2*b,3*b),(0,b-1)),('6','B',(2*b,3*b),(2*b-1,2*b))]
    return (m,n),half+[('7','A',(b+1,2*b-1),(b,2*b))]+rot(m,n,half)
def bricks(a,b,rects):
    out=[]
    for (l,t,(x0,x1),(y0,y1)) in rects:
        w,h=dims(a,b,t); need(x1>x0 and y1>y0 and (x1-x0)%w==0 and (y1-y0)%h==0,'格子',l)
        out+=[(y,x,t) for y in range(y0,y1,h) for x in range(x0,x1,w)]
    return out
def check(a,b,m,n,Ts):
    g=set()
    for (y,x,t) in Ts:
        w,h=dims(a,b,t); need(0<=y and 0<=x and y+h<=m and x+w<=n,'はみ出し')
        for c in itertools.product(range(y,y+h),range(x,x+w)):
            need(c not in g,'重なり',c); g.add(c)
    need(len(g)==m*n,'隙間')
    for k in range(1,n): need(any(x<k<x+dims(a,b,t)[0] for y,x,t in Ts),'縦の切れ目',k)
    for k in range(1,m): need(any(y<k<y+dims(a,b,t)[1] for y,x,t in Ts),'横の切れ目',k)
def crosses(a,b,r,k,v):
    l,t,(x0,x1),(y0,y1)=r; w,h=dims(a,b,t)
    return (x0<k<x1 and (k-x0)%w) if v else (y0<k<y1 and (k-y0)%h)
# 証明の記述: 線 l -> その線をまたぐ長方形の候補 (どれかがまたぐ)
def tabD(a,b,k=3,s=0):
    c=a*b
    def V(l):
        if l<=a+b: return '1' if l<a else '7' if l==a else '2' if l<a+b else '9'
        if (l-a-b)%a: return '3'
        return '4' if l<a+c else '5' if l<a+c+a*s else '6'
    def H(l):
        if l<c: return '1 2'
        if l==c: return '6'
        if l%a: return '7'
        return '8' if l<c+b else '9' if l<(k-1)*c+b else '11'
    return V,H
def tabE(a,b,s=0):
    c=a*b; m=2*c+a+a*s
    def V(l):
        if l%b: return '7' if l<c else '11' if l<c+b else '10'
        return '1' if l<c else '4' if l==c else '5' if l<2*c else '6'
    def H(l):
        if l%a: return '8' if l<c else '11' if l<c+a else '9'
        return '5' if l<c else '1' if l==c else '6' if l<2*c else '3' if l<m-b else '4'
    return V,H
def mirror(N,f):       # 後半の線は、前半の線をまたぐ長方形を 180 度回したものがまたぐ
    def g(k):
        if 2*k<=N: return f(k)
        l=f(N-k); return l[:-1] if l.endswith("'") else l if l==MID else l+"'"
    return g
MID=None
def tabF1(b,e):
    global MID; MID='6'
    return mirror(2*b+e,lambda k:'5' if k<b else '4'),mirror(3*b,lambda k:'1' if k<b else '2' if k==b else '6')
def tabF2(b):
    global MID; MID='7'
    return mirror(3*b,lambda k:"6'" if k<b else '4'),mirror(3*b,lambda k:'1' if k<b else '3')
def tab_ok(a,b,base,tab):
    (m,n),R=base; d={r[0]:r for r in R}; V,H=tab
    check(a,b,m,n,bricks(a,b,R))
    for k in range(1,n): need(any(crosses(a,b,d[l],k,True) for l in V(k).split()),'縦の表',a,b,k)
    for k in range(1,m): need(any(crosses(a,b,d[l],k,False) for l in H(k).split()),'横の表',a,b,k)
# ---- 手術と組み立て (本文の補題・命題の手順どおり) ----
def fill(a,b,t,x0,x1,y0,y1):
    return set() if x0==x1 or y0==y1 else set(bricks(a,b,[('',t,(x0,x1),(y0,y1))]))
def tr(S): return {(x,y,'B' if t=='A' else 'A') for y,x,t in S}
def Eb(a,b,m,n,S,r):
    c=a*b; old=fill(a,b,'A',n-a,n,r,r+c); need(old<=S and r%a==0 and m%a==0 and c<m and a<b,'補題 4.1 の仮定')
    return (S-old)|fill(a,b,'B',n-a,n-a+b,r,r+c)|fill(a,b,'A',n-a+b,n+b,r,r+c)|fill(a,b,'B',n,n+b,0,r)|fill(a,b,'B',n,n+b,r+c,m)
def base(a,b,X): return set(bricks(a,b,X[1]))
def caseI(a,b,k,s,t):
    c=a*b; (m,n),_=X=D(a,b,k,s); S=base(a,b,X)
    for _ in range(t): S=Eb(a,b,m,n,S,(k-1)*c); n+=b
    return m,n,S
def caseII(a,b,s,t):
    (m,n),_=X=E(a,b,s); S=base(a,b,X)
    for _ in range(t): S=Eb(a,b,m,n,S,a*b); n+=b
    return m,n,S
def rows(R):
    out=set()
    for i,r in enumerate(R):
        for j,ch in enumerate(r):
            if ch=='R': out.add((i,j,'B'))
            if ch=='D': out.add((i,j,'A'))
    return out
G65=set(bricks(1,2,F1(2,1)[1]))     # 図 1 (a) = 基本形 F1 (b = 2, e = 1)
G68=rows(['DRLDRLRL','URLURLDD','RLDRLDUU','DDURLURL','UURLDRLD','RLRLURLU'])
def caseOne(b,m0,n0,S,m,n):
    r=[y for y,x,t in S if t=='A' and x==n0-1][0]
    while n0<n: S=Eb(1,b,m0,n0,S,r); n0+=b
    need((m0-1,0,'B') in S,'左下')
    S=tr(S)
    while m0<m: S=Eb(1,b,n0,m0,S,0); m0+=b
    need((m0,n0)==(m,n),'寸法'); return tr(S)
# ---- 第 8 節の手順を、書いてあるとおりに ----
class Count: placed=0        # 置いた回数 (置き直しを含む)
def put(old,new): Count.placed+=len(new-old); return new
def least(a,b,l): return next(x for x in range(1,b+1) if (a*x-l)%b==0)      # x(l)
def test(a,b,l): return l-a*b-a*least(a,b,l)>0                             # 式 (1)
def widen_h(b,m,n,S,times):   # 補題 6.1: 横に b を times 回 (右端の A を使う)
    r=b-1; need((r,n-1,'A') in S,'右端の A')      # 表 6 の r
    for _ in range(times): S=put(S,Eb(1,b,m,n,S,r)); n+=b
    return n,S
def widen_v(b,m,n,S,times):   # 補題 6.1: 縦に b を times 回 (左下隅の B を転置して使う)
    need((m-1,0,'B') in S,'左下'); S=tr(S)
    for _ in range(times): S=put(S,Eb(1,b,n,m,S,0)); m+=b
    return m,tr(S)
def algo(a,b,m,n):
    """切れ目のない a×b ブロックの敷き詰め {(行, 列, 縦, 横)} か None を返す。"""
    Count.placed=0
    d=gcd(a,b)                                              # 手順 1
    if m%d or n%d: return None
    a,b,m,n=a//d,b//d,m//d,n//d
    if a>b: a,b=b,a
    out=lambda S,a,b:{(d*y,d*x,d*dims(a,b,t)[1],d*dims(a,b,t)[0]) for y,x,t in S}
    if (m,n)==(a,b): Count.placed=1; return out({(0,0,'B')},a,b)      # 手順 2
    if (m,n)==(b,a): Count.placed=1; return out({(0,0,'A')},a,b)
    if a==b: return None
    if any(m%z and n%z for z in (a,b)) or not (test(a,b,m) and test(a,b,n)): return None
    if (a,b,m,n)==(1,2,6,6): return None
    c=a*b; flip=False                                       # 手順 3
    def rowcase(m,n,w):            # 表 6 の w 段目の条件 (m, n はその向きでの縦と横)
        if w==1: return a>=2 and m%c==0
        if w==2: return a>=2 and m%a==0 and n%b==0
        if w==3: return a==1 and m%b==0 and not (b==2 and n%2==0)
        return a==1 and b==2 and m%2==0 and n%2==0 and n>=8
    # 場合の選び方は、手順 3 に書いた Lean の build と同じ順: 表 6 の上の段から、どの段でも m, n を入れ替えない向きを先に調べる
    pick=next(((w,f) for w in (1,2,3,4) for f in (False,True) if rowcase(*((n,m) if f else (m,n)),w)),None)
    need(pick,'四つの場合のどれにもあてはまらない',a,b,m,n)
    w,flip=pick
    if flip: m,n=n,m
    x=least(a,b,n)
    if w==1:
        k,s,t=m//c,x-1,(n-c-a*x)//b-1; need(k>=3 and s>=0 and t>=0,'回数')
        X=D(a,b,k,s); r=(k-1)*c
    elif w==2:
        s,t=(m-2*c)//a-1,(n-2*c)//b-1; need(s>=0 and t>=0,'回数'); X=E(a,b,s); r=c
    if w<=2:
        S=put(set(),base(a,b,X)); M,N=X[0]                  # 手順 3 の終わり
        for _ in range(t): S=put(S,Eb(a,b,M,N,S,r)); N+=b   # 手順 4
    elif w==3:
        k,t=m//b,(n-b-x)//b-1; need(k>=3 and t>=0,'回数'); X=F1(b,x) if x<b else F2(b)
        S=put(set(),base(1,b,X)); M,N=X[0]; N,S=widen_h(b,M,N,S,t); M,S=widen_v(b,M,N,S,k-3)
    else:
        i,j=(m-6)//2,(n-8)//2; need(i>=0 and j>=0,'回数')
        S=put(set(),set(G68)); M,N=6,8; N,S=widen_h(2,M,N,S,j); M,S=widen_v(2,M,N,S,i)
    need((M,N)==(m,n),'寸法')
    if flip: S=tr(S)                                        # 手順 5 (拡大は out がする)
    return out(S,a,b)
def check_out(a,b,m,n,S):      # 型を使わない検査: 重なり、隙間、切れ目
    g=set()
    for y,x,h,w in S:
        need((h,w) in ((a,b),(b,a)) and y>=0 and x>=0 and y+h<=m and x+w<=n,'寸法かはみ出し')
        for c in itertools.product(range(y,y+h),range(x,x+w)): need(c not in g,'重なり',c); g.add(c)
    need(len(g)==m*n,'隙間')
    V={k for y,x,h,w in S for k in range(x+1,x+w)}; H={k for y,x,h,w in S for k in range(y+1,y+h)}
    need(V==set(range(1,n)) and H==set(range(1,m)),'切れ目')
def twopos(a,b,n): return sum(1 for x in range(1,n) if n-a*x>0 and (n-a*x)%b==0)>=2
def rep(a,b,n): return any(n-a*b-a*x>0 and (n-a*b-a*x)%b==0 for x in range(1,n))
if __name__=='__main__':
    if len(sys.argv)>1: sys.exit('使い方: python3 gen.py  (引数はない。図は、このプログラムのあるフォルダの figs/ に書き出す)')
    cp=[(a,b) for b in range(3,12) for a in range(2,b) if gcd(a,b)==1]
    for a,b in cp:
        for s in range(4):
            for k in (3,4,5): tab_ok(a,b,D(a,b,k,s),tabD(a,b,k,s))
            tab_ok(a,b,E(a,b,s),tabE(a,b,s))
    for b in range(2,14):
        for e in range(1,b): tab_ok(1,b,F1(b,e),tabF1(b,e))
        if b>=3: tab_ok(1,b,F2(b),tabF2(b))
    print('基本形: D (q=3,4,5, s=0..3) と E (s=0..3) は',len(cp),'組の (a,b)、F1 は b=2..13、F2 は b=3..13 で確認')
    N=0
    for a,b in [(2,3),(3,4),(2,5),(3,5),(4,5)]:
        for k in (3,4,5):
            for s in range(0,3):
                for t in range(0,3):
                    m,n,S=caseI(a,b,k,s,t); need((m,n)==(k*a*b,a*b+a*(s+1)+b*(t+1)),'寸法'); check(a,b,m,n,S); N+=1
        for s in range(4):
            for t in range(4):
                m,n,S=caseII(a,b,s,t); need((m,n)==(a*(2*b+1+s),b*(2*a+1+t)),'寸法'); check(a,b,m,n,S); N+=1
    for b in (3,4,5,6):
        for k in (3,4,5):
            for n in range(2*b+1,4*b+3):
                e=(n-2*b-1)%b+1; X=F1(b,e) if e<b else F2(b)
                check(1,b,b*k,n,caseOne(b,3*b,2*b+e,base(1,b,X),b*k,n)); N+=1
    for m in range(5,17):
        for n in range(5,17):
            if m*n%2==0 and (m,n)!=(6,6):
                if n%2: S=caseOne(2,6,5,G65,m,n)
                elif m%2: S=tr(caseOne(2,6,5,G65,n,m))
                elif n>=8: S=caseOne(2,6,8,G68,m,n)
                else: S=tr(caseOne(2,6,8,G68,n,m))
                check(1,2,m,n,S); N+=1
    print('本文の手順で組み立てた盤面:',N,'個すべて切れ目なし')
    for a,b in [(1,2),(1,3),(2,3),(3,5),(4,7)]:
        for n in range(1,200): need(twopos(a,b,n)==rep(a,b,n),'補題 2.2',a,b,n)
    # 第 8 節の手順: 出した敷き詰めを検査し、「存在しない」と答えた盤面では定理 1.4 の条件が成り立たないことを確かめる
    made=none=0; ratio=0
    for a,b,L in [(1,1,6),(2,2,8),(1,2,16),(2,1,16),(1,3,18),(1,4,20),(2,3,30),(3,2,30),(2,4,28),(4,2,28),(3,4,45),(2,5,40),(3,5,50),(4,6,60)]:
        for m in range(1,L+1):
            for n in range(1,L+1):
                S=algo(a,b,m,n); one=(m,n) in ((a,b),(b,a))
                g=a!=b and all(m%z==0 or n%z==0 for z in (a,b)) and twopos(a,b,m) and twopos(a,b,n) and not (b==2*a and m==n==6*a) and not (a==2*b and m==n==6*b)
                need((S is not None)==(one or g),'判定',a,b,m,n)
                if S is None: none+=1; continue
                check_out(a,b,m,n,S); made+=1; N=m*n//(a*b); need(len(S)==N and 2*Count.placed<3*N,'置いた回数',a,b,m,n,Count.placed,N); ratio=max(ratio,Count.placed/N)
    print('第 8 節の手順: 敷き詰めを出した盤面',made,'個、存在しないと答えた盤面',none,'個、置いた回数は最大で枚数の %.2f 倍'%ratio)
    # 置いた回数の比: 基本形 E から横だけに広げると、1+a/(2b+1) に下から近づく
    for a,b,m,n in [(2,3,14,93),(9,10,189,1190)]:
        S=algo(a,b,m,n); N=m*n//(a*b); need(len(S)==N and 2*Count.placed<3*N and Count.placed/N<1+a/(2*b+1),'比',a,b)
        print('  %dx%d ブロックで %dx%d: 置いた回数は枚数の %.3f 倍 (極限 %.3f)'%(a,b,m,n,Count.placed/N,1+a/(2*b+1)))
    # 陰性対照: わざと壊したものが落ちること
    bad=0
    X=D(2,3,4,1); i=[r[0] for r in X[1]].index('8'); R=list(X[1]); R[i]=('8','A',(4,6),(6,9))
    tests=[lambda:check(2,3,24,13,bricks(2,3,R)),
           lambda:check(2,3,24,13,bricks(2,3,X[1])[1:]),
           lambda:check(1,2,6,6,list(fill(1,2,'B',0,6,0,6))),
           lambda:tab_ok(1,3,D(1,3),tabD(1,3)),
           lambda:tab_ok(1,2,F2(2),tabF2(2)),
           lambda:tab_ok(2,3,D(2,3),(tabD(2,3)[0],lambda l:'10')),
           lambda:Eb(2,3,18,11,base(2,3,D(2,3)),2)]
    for f in tests:
        try: f()
        except Bad as x: bad+=1; print('  対照が落ちた理由:',x)
    need(bad==len(tests),'陰性対照が通ってしまった',bad); print('陰性対照',bad,'件はすべて失敗を検出')
    # ---- 図 ----
    def pic(a,b,m,n,S,R=None,u=0.3,fault=None,name=''):
        o=['\\begin{tikzpicture}[x=%.3fcm,y=-%.3fcm]'%(u,u)]
        for y,x,t in sorted(S):
            w,h=dims(a,b,t); o.append('\\filldraw[brick,fill=%s] (%d,%d) rectangle (%d,%d);'%('colA' if t=='A' else 'colB',x,y,x+w,y+h))
        o.append('\\draw[line width=1pt] (0,0) rectangle (%d,%d);'%(n,m))
        for (l,t,(x0,x1),(y0,y1)) in R or []:
            o.append('\\draw[line width=1.1pt] (%d,%d) rectangle (%d,%d);'%(x0,y0,x1,y1))
            o.append('\\node[lab] at (%.1f,%.1f) {%s};'%((x0+x1)/2,(y0+y1)/2,l))
        for k in fault or []: o.append('\\draw[red!80!black,line width=1.6pt,dashed] (%d,-0.5) -- (%d,%.1f);'%(k,k,m+.5))
        o.append('\\end{tikzpicture}'); open(FIGS+name+'.tex','w',encoding='utf-8').write('\n'.join(o))
    check(1,2,6,5,G65); check(1,2,6,8,G68)
    need({(6-y-(2 if t=='A' else 1),8-x-(1 if t=='A' else 2),t) for y,x,t in G68}==G68,'図 1 (b) の 180 度対称')
    for k,(y,x) in zip((1,2,3,4),((2,0),(0,1),(4,2),(2,3))): need((y,x,'B') in G68 and x+1==k,'図 1 (b) の縦線',k)
    for k,(y,x) in zip((1,2,3),((0,0),(1,6),(2,2))): need((y,x,'A') in G68 and y+1==k,'図 1 (b) の横線',k)
    pic(1,2,6,5,G65,u=.55,name='d65'); pic(1,2,6,8,G68,u=.55,name='d68')
    # 命題 6.4 の証明のそばに置く図: 図 1 (b) と同じ配置に、行と列の番号 (マスの番号) をつける
    pic(1,2,6,8,G68,u=.50,name='d68t'); t=open(FIGS+'d68t.tex',encoding='utf-8').read().split('\n'); need(t[-1]=='\\end{tikzpicture}','d68t')
    t[-1:]=['\\node[font=\\scriptsize,anchor=south,inner sep=2pt] at (%.1f,0) {%d};'%(j+.5,j) for j in range(8)]+['\\node[font=\\scriptsize,anchor=east,inner sep=3pt] at (0,%.1f) {%d};'%(i+.5,i) for i in range(6)]+['\\end{tikzpicture}']
    open(FIGS+'d68t.tex','w',encoding='utf-8').write('\n'.join(t))
    # 6x6: 切れ目が縦線 1 本だけの敷き詰めを探す
    def search():
        g=[[0]*6 for _ in range(6)]; S=[]
        def rec():
            p=next(((i,j) for i in range(6) for j in range(6) if not g[i][j]),None)
            if p is None:
                V=[k for k in range(1,6) if not any(t=='B' and x==k-1 for y,x,t in S)]
                H=[k for k in range(1,6) if not any(t=='A' and y==k-1 for y,x,t in S)]
                return (V,H) if len(V)==1 and not H else None
            i,j=p
            for t,(i2,j2) in (('A',(i+1,j)),('B',(i,j+1))):
                if i2<6 and j2<6 and not g[i2][j2]:
                    g[i][j]=g[i2][j2]=1; S.append((i,j,t)); r=rec()
                    if r: return r
                    S.pop(); g[i][j]=g[i2][j2]=0
        r=rec(); return S,r
    S,(V,H)=search(); need(len(S)==18,'6x6'); print('6x6 の図: 切れ目は縦線',V,'だけ'); pic(1,2,6,6,S,u=.55,fault=V,name='d66')
    for nm,a,b,X,u in [('D0',2,3,D(2,3),.40),('D',2,3,D(2,3,4,1),.40),('E0',2,3,E(2,3),.40),('E',2,3,E(2,3,2),.40),('F1',1,4,F1(4,2),.5),('F2',1,4,F2(4),.5)]:
        (m,n),R=X; pic(a,b,m,n,bricks(a,b,R),R,u=u,name=nm)
    # 手順の図: 4×6 ブロックで 48×32 の盤面を作る。ex1-ex5 = 手順 1-5
    U=.170
    def frame(name,body,top,left=0,right=0,bottom=.6):
        o=['\\begin{tikzpicture}[x=%.3fcm,y=-%.3fcm,font=\\footnotesize,inner sep=1.5pt]'%(U,U),
           '\\path (%.1f,%.1f) (%.1f,%.1f);'%(-left,-top,16+right,24+bottom)]+body+['\\end{tikzpicture}']
        open(FIGS+name+'.tex','w',encoding='utf-8').write('\n'.join(o))
    def blk(S,old=()):
        o=[]
        for y,x,t in sorted(S):
            w,h=dims(2,3,t); o.append('\\filldraw[brick,fill=%s] (%d,%d) rectangle (%d,%d);'%(('colA' if t=='A' else 'colB'),x,y,x+w,y+h))
            if old and (y,x,t) not in old: o.append('\\fill[pattern=north east lines,pattern color=black!60] (%d,%d) rectangle (%d,%d);'%(x,y,x+w,y+h))   # 新しく置いたもの
        return o
    box=lambda m,n:'\\draw[line width=1pt] (0,0) rectangle (%d,%d);'%(n,m)
    s1=caseI(2,3,4,1,0)[2]; s2=caseI(2,3,4,1,1)[2]; cut=(11,18,13,24)
    check(2,3,24,13,s1); check(2,3,24,16,s2)
    need({(y,x) for y,x,t in s1-s2}=={(y,x) for y,x,t in s1 if 11<=x<13 and 18<=y<24},'赤い枠',s1-s2)      # 赤い枠 = 取り除いた柱
    need(algo(2,3,24,16)=={(y,x)+dims(2,3,t)[::-1] for y,x,t in s2},'例の図と手順の出力')
    need(algo(4,6,48,32)=={(2*y,2*x,2*h,2*w) for y,x,h,w in algo(2,3,24,16)},'例の手順 5')
    grid=['\\draw[black!35,line width=.25pt] (0,0) (0,0)'+''.join(' (%d,0)--(%d,24)'%(k,k) for k in range(1,16))+''.join(' (0,%d)--(16,%d)'%(k,k) for k in range(1,24))+';']
    frame('ex1',grid+['\\filldraw[brick,fill=black!25,line width=.7pt] (0,0) rectangle (3,2);',box(24,16),
        '\\node[above] at (8,0) {$32\\to16$};','\\node[above,rotate=90] at (0,12) {$48\\to24$};',
        '\\node[right,fill=white,inner sep=1pt] at (3.6,1.1) {$4\\times6\\to2\\times3$};'],3.6,2.4)
    def strip(parts,v,off):          # 長さ 2 と 3 の区切り。v なら左の辺、そうでなければ上の辺に沿って描く
        o=[]; p=0
        for q in parts:
            c='black!12' if q==2 else 'black!45'; r=(off,p,off+1,p+q) if v else (p,off,p+q,off+1)
            o.append('\\filldraw[fill=%s,line width=.4pt] (%.1f,%.1f) rectangle (%.1f,%.1f);'%((c,)+r)); p+=q
        need(p==(24 if v else 16),'分け方',parts); return o
    frame('ex2',strip([2]*5+[3]*2,False,-3.1)+strip([2]*2+[3]*4,False,-1.6)+strip([2]*6+[3]*4,True,-3.1)+strip([2]*3+[3]*6,True,-1.6)
        +[box(24,16),'\\node[right] at (16,-2.1) {$16$};','\\node[below] at (-2.1,24) {$24$};','\\node[align=center] at (8,12) {(G1)--(G3) が\\\\成り立つので\\\\存在する\\\\[4pt] （外の棒は (G2)）};'],3.6,3.6,2.4)
    def ticks(rows,cols):          # 行と列の目盛り: 行 r の上の辺、列 c の左の辺の位置に番号を書く
        return ['\\draw[line width=.4pt] (-.5,%d)--(0,%d);\\node[font=\\scriptsize,anchor=east,inner sep=1pt] at (-.6,%d) {%d};'%(r,r,r,r) for r in rows]+['\\draw[line width=.4pt] (%d,24)--(%d,24.5);\\node[font=\\scriptsize,anchor=%s,inner sep=1pt] at (%d,24.6) {%d};'%(c,c,{11:'north east',13:'north west'}.get(c,'north') if 13 in cols else 'north',c,c) for c in cols]
    TR,TC=[0,9,12,15,18,21,24],[0,11,13]
    need(all((r,11,'A') in s1 for r in (0,9,12,15,18,21)) and sum(1 for y,x,t in s1 if t=='A' and x==11)==6,'右端の列の A 型の上端の行')
    cut2=(11,12,13,18)             # 注意 8.2 の、もう一つの柱 (上端の行 r = 12)
    frame('ex3',blk(s1)+['\\draw[red!80!black,line width=2pt] (%d,%d) rectangle (%d,%d);'%cut,'\\draw[red!80!black,line width=1pt,densely dashed] (%.2f,%.2f) rectangle (%.2f,%.2f);'%(cut2[0]+.18,cut2[1]+.18,cut2[2]-.18,cut2[3]-.18),box(24,13),'\\draw[line width=.7pt,densely dashed] (13,0)--(16,0)--(16,24)--(13,24);',
        '\\node at (14.5,12) {$3$};','\\node[above] at (6.5,0) {$24\\times13$};']+ticks(TR,TC),3.6,2.6,0,2.6)
    frame('ex4',blk(s2,s1)+[box(24,16),'\\draw[line width=.9pt,dashed] (13,-.6) -- (13,24.6);','\\node[above] at (8,-.6) {$24\\times16$};']+ticks(TR,[0,11,16]),3.6,2.6,0,2.6)
    frame('ex5',blk(s2)+[box(24,16),'\\node[above] at (8,0) {$16\\to32$};','\\node[above,rotate=90] at (0,12) {$24\\to48$};'],3.6,2.2)
    print('手順の図の枚数',len(s1),len(s2))
