"""互いに素でないブロックの帰着 (論文の命題) を総当たりで確かめる。証明ではない。
a=d*a', b=d*b' のとき: (m,n) に存在 <=> d|m, d|n かつ (m/d,n/d) に a'xb' で存在。"""
import sys
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
if len(sys.argv)!=2: sys.exit('使い方: python3 noncoprime_check.py ../brick_faultfree_lean/scripts')
sys.path.insert(0,sys.argv[1])
from crosscheck import exists_ff
bad=0
for a,b,d,N in [(2,4,2,14),(2,2,2,8),(3,3,3,9),(2,6,2,15),(3,6,3,15)]:
    pos=cnt=0
    for m in range(1,N+1):
        for n in range(m,N+1):
            l=bool(exists_ff(a,b,m,n)); r=m%d==0 and n%d==0 and bool(exists_ff(a//d,b//d,m//d,n//d))
            cnt+=1; pos+=l
            if l!=r: bad+=1; print('食い違い',a,b,m,n,l,r)
    print(f'{a}x{b}: 1<=m<=n<={N} の {cnt} 盤面、存在 {pos}、累計の食い違い {bad}')
# 陰性対照: 縮小率を誤ると食い違いが出ること
w=sum(bool(exists_ff(2,4,m,n))!=bool(exists_ff(1,2,m,n)) for m in range(1,9) for n in range(m,9))
print('陰性対照 (縮小しない場合) の食い違い:',w)
if bad or not w: raise SystemExit('失敗')
# 互いに素でない場合も含む判定 (論文の定理 1.4、Lean の GeneralCondition) との比較
def two(a,b,n): return sum(1 for x in range(1,n) if n-a*x>0 and (n-a*x)%b==0)>=2
def cond(a,b,m,n,third=True):
    ok=(m%a==0 or n%a==0) and (m%b==0 or n%b==0) and two(a,b,m) and two(a,b,n)
    ex=(b==2*a and m==n==6*a) or (a==2*b and m==n==6*b)
    return ok and not (third and ex)
def judge(a,b,m,n,third=True): return (m,n) in ((a,b),(b,a)) or (a!=b and cond(a,b,m,n,third))
bad=tot=0
for a,b,N in [(1,1,6),(2,2,8),(3,3,9),(1,2,12),(2,4,14),(4,2,14),(3,6,18),(2,6,18),(1,3,14),(2,3,18)]:
    for m in range(1,N+1):
        for n in range(m,N+1):
            tot+=1; bad+= bool(exists_ff(a,b,m,n))!=judge(a,b,m,n)
print('判定の定理との比較:',tot,'盤面、食い違い',bad)
c=[(a,b,6*min(a,b)) for a,b in [(1,2),(2,4),(3,6)] if bool(exists_ff(a,b,6*a,6*a))!=judge(a,b,6*a,6*a,False)]
print('陰性対照 (条件 3 を外す) で食い違う正方形の盤面 (a, b, 辺):',c)
if bad or len(c)!=3: raise SystemExit('失敗')
