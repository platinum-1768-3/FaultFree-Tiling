# 十分性の構成 (論文の第 5、6 節) を実際に組み立てて検査する。証明ではない。
# ブロックは (行, 列, 型)。型 'A' は横 a・縦 b、'B' は横 b・縦 a。
# 論文の gen.py とは別に書いたもので、基本形 E は B の格子の一部を取り替える、という作り方で組み立てる。
from math import gcd
import sys

class Bad(Exception): pass
def need(c,*m):          # assert は python3 -O で消えるので使わない
    if not c: raise Bad(*m)

def dims(a,b,t): return (b,a) if t=='A' else (a,b)   # (height,width)
def fill(a,b,y,x,h,w,t):
    hh,ww = dims(a,b,t)
    need(h % hh == 0 and w % ww == 0, (y,x,h,w,t))
    return {(yy,xx,t) for yy in range(y,y+h,hh) for xx in range(x,x+w,ww)}
def check(a,b,m,n,T):
    g = [[0]*n for _ in range(m)]
    for (y,x,t) in T:
        hh,ww = dims(a,b,t)
        need(y>=0 and x>=0 and y+hh<=m and x+ww<=n, ('out', (y,x,t), m, n))
        for yy in range(y,y+hh):
            for xx in range(x,x+ww):
                need(g[yy][xx]==0, ('overlap', yy, xx))
                g[yy][xx]=1
    need(all(all(r) for r in g), 'uncovered')
    for k in range(1,n):
        need(any(x<k<x+dims(a,b,t)[1] for (y,x,t) in T), ('vfault',k))
    for k in range(1,m):
        need(any(y<k<y+dims(a,b,t)[0] for (y,x,t) in T), ('hfault',k))
    return True
def transpose(T): return {(x,y,'A' if t=='B' else 'B') for (y,x,t) in T}

def D(a,b,q,s):
    """基本形 D: q ab x (ab + a + b + a s)"""
    c=a*b; w=a*s; T=set()
    T|=fill(a,b,0,0,c,a,'A')
    T|=fill(a,b,0,a,c,b,'B')
    T|=fill(a,b,0,a+b,b,c+w,'A')
    T|=fill(a,b,b,a+b,c,c-b,'B')
    if s: T|=fill(a,b,b,a+c,c,w,'A')
    T|=fill(a,b,b,a+c+w,c,b,'B')
    T|=fill(a,b,c,0,(q-1)*c,b,'B')
    T|=fill(a,b,c,b,b,a,'A')
    T|=fill(a,b,c+b,b,(q-2)*c,c,'B')
    T|=fill(a,b,c+b,b+c,(q-2)*c,a+w,'A')
    T|=fill(a,b,(q-1)*c+b,b,c-b,c+a+w,'A')
    return T
def E(a,b,s):
    """基本形 E: a (2b + 1 + s) x b (2a + 1)。論文の表とは別の作り方で組み立てる"""
    c=a*b; m=2*c+a; n=2*c+b; w=a*s
    T=fill(a,b,0,0,m,n,'B')                     # s = 0: B の格子の、四か所の c x c の正方形を A に取り替える
    for y,x in ((a,0),(c+a,b),(0,c),(c,c+b)):
        T=(T-fill(a,b,y,x,c,c,'B'))|fill(a,b,y,x,c,c,'A')
    if s:                                       # 下側の正方形の最下段を a s だけ下げ、あいた所と左右を B で埋める
        U=fill(a,b,m-b,b,b,c,'A'); need(U<=T, 'E')
        T=(T-U)|fill(a,b,m-b+w,b,b,c,'A')|fill(a,b,m-b,b,w,c,'B')|fill(a,b,m,0,w,b,'B')|fill(a,b,m,c+b,w,c,'B')
    return T
def rot180(b,m,n,T): return {(m-y-dims(1,b,t)[0],n-x-dims(1,b,t)[1],t) for (y,x,t) in T}
def F1(b,c):
    a=1; m,n=3*b,2*b+c; T=set()
    T|=fill(a,b,0,0,b,c,'A')
    T|=fill(a,b,b-1,b+c,b,b,'A')
    T|=fill(a,b,0,c,b-1,2*b,'B')
    T|=fill(a,b,b-1,c,1,b,'B')
    T|=fill(a,b,b,0,1,b,'B')
    return T|rot180(b,m,n,T)|fill(a,b,b,b,b,c,'A')  # 3b x (2b+c)
def F2(b):
    a=1; T=set()
    T|=fill(a,b,0,0,b,b-1,'A')
    T|=fill(a,b,0,2*b-1,2*b,1,'A')
    T|=fill(a,b,b-1,2*b,b,b,'A')
    T|=fill(a,b,0,b-1,b,b,'B')
    T|=fill(a,b,0,2*b,b-1,b,'B')
    T|=fill(a,b,2*b-1,2*b,1,b,'B')
    return T|rot180(b,3*b,3*b,T)|fill(a,b,b,b+1,b,b-2,'A')  # 3b x 3b

def E_b(a,b,m,n,T,r):
    """右端の柱の取り替え (補題 4.1): 行 r から始まる A の柱を使って横を b 広げる"""
    ab=a*b
    S=fill(a,b,r,n-a,ab,a,'A'); need(S<=T and r%a==0 and m%a==0 and a<b, 'E_b')
    return (T-S)|fill(a,b,r,n-a,ab,b,'B')|fill(a,b,r,n-a+b,ab,a,'A')|fill(a,b,0,n,r,b,'B')|fill(a,b,r+ab,n,m-r-ab,b,'B')

def twopos(a,b,n): return sum(1 for x in range(1,n//a+1) if n-a*x>0 and (n-a*x)%b==0)>=2

def build(a,b,m,n):
    """a < b が互いに素のとき、m x n の盤面の切れ目のない敷き詰め。条件を満たさなければ None"""
    ab=a*b
    if a>=2:
        if m%ab==0:
            k=m//ab
            # n = n0 + a s + b t, s<b
            n0=ab+a+b
            if k<3 or n<n0: return None
            s=None
            for ss in range(b):
                if n-n0-a*ss>=0 and (n-n0-a*ss)%b==0: s=ss;break
            if s is None: return None
            T=D(a,b,k,s); w=n0+a*s
            while w<n:
                T=E_b(a,b,m,w,T,(k-1)*ab); w+=b
            return T
        if n%ab==0:
            T=build(a,b,n,m); return None if T is None else transpose(T)
        if m%a==0 and n%b==0:
            M=m//a; N=n//b
            if M<2*b+1 or N<2*a+1: return None
            T=E(a,b,M-(2*b+1)); w=b*(2*a+1)
            while w<n:
                T=E_b(a,b,m,w,T,ab); w+=b
            return T
        if m%b==0 and n%a==0:
            T=build(a,b,n,m); return None if T is None else transpose(T)
        return None
    else:
        # a == 1
        if b==2: return None
        if m%b==0:
            if m<3*b or n<2*b+1: return None
            c=(n-2*b)%b   # n = 2b + c + j b
            if c==0:
                T=F2(b); w=3*b
            else:
                T=F1(b,c); w=2*b+c
            h=3*b
            # 横を広げる: 右端の列にある A の行
            def right_A_row(T,w):
                for (y,x,t) in T:
                    if t=='A' and x==w-1: return y
            while w<n:
                T=E_b(1,b,h,w,T,right_A_row(T,w)); w+=b
            # 縦を広げる: 転置して E_b を使い、転置して戻す
            T=transpose(T)
            hh=h
            while hh<m:
                T=E_b(1,b,n,hh,T,right_A_row(T,hh)); hh+=b
            return transpose(T)
        if n%b==0:
            T=build(a,b,n,m); return None if T is None else transpose(T)
        return None

def graham(a,b,p,q):
    c1=all((p%t==0 or q%t==0) for t in (a,b))
    return c1 and twopos(a,b,p) and twopos(a,b,q) and not ((a,b)==(1,2) and p==6 and q==6)

if __name__=='__main__':
    sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
    if len(sys.argv)!=4: sys.exit('使い方: python3 construct.py a b L')
    A=int(sys.argv[1]); B=int(sys.argv[2]); L=int(sys.argv[3])
    if not (1<=A<B and gcd(A,B)==1) or (A,B)==(1,2):
        sys.exit('互いに素で a < b の組だけに使える (1x2 は 6x8 の敷き詰めも使うので対象外。論文の gen.py で確かめる)')
    cnt=0
    for m in range(1,L+1):
        for n in range(1,L+1):
            if graham(A,B,m,n):
                try:
                    T=build(A,B,m,n)
                    need(T is not None, 'none')
                    check(A,B,m,n,T)
                except Bad as e:
                    print('FAIL',A,B,m,n,e); sys.exit(1)
                cnt+=1
    if cnt==0: sys.exit('条件を満たす盤面が範囲に一つもない。L を大きくする')
    print(A,B,'boards up to',L,': all',cnt,'valid boards constructed and verified')
