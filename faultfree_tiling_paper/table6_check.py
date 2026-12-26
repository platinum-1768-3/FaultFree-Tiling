"""論文の表 6 (敷き詰めを作る手順の表) と、Lean の関数の突き合わせ。
実行例: python3 table6_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean

1. 表 6 の式を tex から読み取り、その式のとおりに基本形を置いて広げた結果 (敷き詰めと、置いた回数) が、
   Lean の caseD, caseE, caseF, caseTwo の出力と一致することを、それぞれの場合にあてはまる盤面で確かめる。
2. 文章の手順 1-5 のとおりに書いた gen.py の algo と、Lean の build を比べる。algo は、場合の選び方も build と同じ順
   (手順 3 に書いた順) にしてあるので、答えの有無、敷き詰め、回数のすべてを比べる。
先に brick_faultfree_lean で lake build を済ませておく。基本形の一枚一枚は gen.py の D, E, F1, F2 を使う
(これらと論文の表 2-5、Lean の定義との一致は lean_geom_check.py と gen.py が調べる)。"""
import re,sys,subprocess,tempfile,os,shutil
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
import gen
from gen import D,E,F1,F2,G68,bricks,Eb,tr,least,need,Count,algo
def xi(a,b,l): return least(a,b,l)
def getrows(tex):
    t=tex[tex.index('\\label{tab:algo}'):]; t=t[t.index('\\midrule')+8:t.index('\\bottomrule')]
    R=[]
    for part in t.split('\\addlinespace'):
        ls=[l.split('&') for l in part.split('\\\\') if l.count('&')==2]; R.append([' '.join(c[i].strip() for c in ls) for i in range(3)])
    need(len(R)==4,'表 6 の行の数',len(R)); return R
def expr(s):      # TeX の式 -> 整数の計算。割り算は割り切れることを確かめる
    s=s.replace('\\xi(n)','X').replace('\\,','*').replace('{','').replace('}','').replace(' ','')
    s=re.sub(r'(\d)([a-zX(])',r'\1*\2',s); s=re.sub(r'(?<=[a-zX)])(?=[a-zX(])','*',s)
    if not re.fullmatch(r'[-+*/()\dabcmnqsX]*',s): raise gen.Bad('読めない式',s)
    s=re.sub(r'(?<![\w.])([a-zX]|\d+)',r'Z(\1)',s)
    return s
class Z(int):
    def __add__(s,o): return Z(int(s)+int(o))
    def __sub__(s,o): return Z(int(s)-int(o))
    def __mul__(s,o): return Z(int(s)*int(o))
    def __truediv__(s,o): need(int(s)%int(o)==0,'割り切れない',int(s),int(o)); return Z(int(s)//int(o))
def ev(e,env): return int(eval(e,{'Z':Z},dict(env)))
def pick(pat,s): 
    m=re.findall(pat,s); need(len(m)==1,'表 6 の読み取り',pat,s,m); return m[0]
def plan(tex):
    r=getrows(tex); times=r'に \$([b2])\$ ずつ、\$([^$]*)\$ 回'
    P={}
    # 「場合」の列と、F1, F2 の使い分けの条件は、下の applies と run に書いた条件と同じ文面であることを確かめる
    want=[r'$a\ge2$, $ab\mid m$',r'$a\ge2$, $a\mid m$, $b\mid n$',r'$a=1$, $b\mid m$ （$b=2$ なら $2\nmid n$）',r'$a=1$, $b=2$, $2\mid m,n$, $n\ge8$']
    for i in range(4): need(' '.join(r[i][0].split())==want[i],'表 6 の「場合」',i,r[i][0])
    need(re.fullmatch(r'\$\\xi\(n\)<b\$ なら \$F_1\$（\$e=[^$]*\$）、 \$\\xi\(n\)=b\$ なら \$F_2\$',r[2][1].strip()),'F1 と F2 の使い分け',r[2][1])
    need('$D$' in r[0][1] and '$E$' in r[1][1] and 'F_1' in r[2][1] and 'F_2' in r[2][1] and '(b)' in r[3][1],'基本形の名前')
    P['D']=dict(q=expr(pick(r'\$q=([^$]*)\$',r[0][1])),s=expr(pick(r'\$s=([^$]*)\$',r[0][1])),h=pick('横'+times,r[0][2]),r=expr(pick(r'\$r=([^$]*)\$',r[0][2])))
    P['E']=dict(s=expr(pick(r'\$s=([^$]*)\$',r[1][1])),h=pick('横'+times,r[1][2]),r=expr(pick(r'\$r=([^$]*)\$',r[1][2])))
    P['F']=dict(e=expr(pick(r'\$e=([^$]*)\$',r[2][1])),h=pick('横'+times,r[2][2]),v=pick('縦'+times,r[2][2]),r=expr(pick(r'\$r=([^$]*)\$',r[2][2])))
    P['T']=dict(h=pick('横'+times,r[3][2]),v=pick('縦'+times,r[3][2]),r=expr(pick(r'\$r=([^$]*)\$',r[3][2])))
    for p in P.values():
        for k in 'hv':
            if k in p: p[k]=expr(p[k][1])
    return P
def run(P,w,a,b,m,n):       # 表 6 の一行を実行: (敷き詰め, 置いた回数)
    env=dict(a=a,b=b,c=a*b,m=m,n=n,X=xi(a,b,n)); p=P[w]
    if w=='D': env['q']=ev(p['q'],env); X=D(a,b,env['q'],ev(p['s'],env))
    if w=='E': X=E(a,b,ev(p['s'],env))
    if w=='F': X=F1(b,ev(p['e'],env)) if env['X']<b else F2(b)
    S,(M,N)=(set(G68),(6,8)) if w=='T' else (set(bricks(a,b,X[1])),X[0])
    cnt=len(S); r=ev(p['r'],env); h=ev(p['h'],env); v=ev(p['v'],env) if 'v' in p else 0; need(h>=0 and v>=0,'回数が負')
    def step(M,N,S,r,k):
        nonlocal cnt
        for _ in range(k): S2=Eb(a,b,M,N,S,r); cnt+=len(S2-S); S=S2; N+=b
        return N,S
    N,S=step(M,N,S,r,h)
    if v: S=tr(S); M,S=step(N,M,S,0,v); S=tr(S)
    need((M,N)==(m,n),'できた盤面の大きさ',w,a,b,(M,N),(m,n)); return S,cnt
def applies(a,b,m,n):
    out=[]
    if a>=2 and m%(a*b)==0: out.append('D')
    if a>=2 and m%a==0 and n%b==0: out.append('E')
    if a==1 and m%b==0 and (b!=2 or n%2): out.append('F')
    if a==1 and b==2 and m%2==0 and n%2==0 and n>=8: out.append('T')
    return out
def lean(L,items):          # items: (関数の呼び出しの文字列) の一覧。それぞれ (集合, 回数) か None を返す
    src='import BrickFaultFree\nopen BrickFaultFree\n'\
     'unsafe def sh (S : Layout) : String := S.1.val.unquot.foldl (fun s (β : Brick) => s ++ " " ++ toString ((β.row * 100000 + β.col) * 2 + β.rot.toNat)) (toString S.2)\n'\
     'unsafe def main1 : IO Unit := do\n'+''.join(f'  IO.println ({x})\n' for x in items)+'#eval main1\n'
    with tempfile.TemporaryDirectory() as d:
        f=os.path.join(d,'T6.lean'); open(f,'w',encoding='utf-8').write(src)
        p=subprocess.run(['lake','env','lean',f],cwd=L,capture_output=True,text=True)
    out=p.stdout.strip().split('\n')
    if p.returncode or len(out)!=len(items): raise SystemExit('Lean の実行に失敗: '+(p.stdout+p.stderr)[:1500])
    R=[]
    for l in out:
        if l=='none': R.append(None); continue
        v=[int(x) for x in l.split()]; R.append(({(x//2//100000,x//2%100000,'A' if x%2 else 'B') for x in v[1:]},v[0]))
    return R
if __name__=='__main__':
    if len(sys.argv)!=3: sys.exit('使い方: python3 table6_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean')
    if not shutil.which('lake'): sys.exit('lake が見つからない。このプログラムは Lean を使う。elan で Lean を入れ、brick_faultfree_lean で lake build を済ませてから走らせる。')
    tex=open(sys.argv[1],encoding='utf-8').read(); L=sys.argv[2]; P=plan(tex)
    T=[]; lim={(1,2):16,(1,3):18,(1,4):20,(2,3):30,(2,5):36,(3,4):42,(3,5):48}
    for (a,b),k in lim.items():
        for m in range(1,k+1):
            for n in range(1,k+1):
                if gen.test(a,b,m) and gen.test(a,b,n) and (a,b,m,n)!=(1,2,6,6): T+=[(w,a,b,m,n) for w in applies(a,b,m,n)]
    call={'D':'caseD {a} {b} {m} {n}','E':'caseE {a} {b} {m} {n}','F':'caseF {b} {m} {n}','T':'caseTwo {m} {n}'}
    BL=[(1,1,4),(2,2,6),(1,2,11),(2,1,11),(2,3,24),(3,2,24),(2,4,22),(1,3,13),(4,6,48)]
    B=[(a,b,m,n) for a,b,k in BL for m in range(1,k+1) for n in range(1,k+1) if (a,b)!=(4,6) or (m>=22 and n>=22 and m%2==0==n%2)]
    # 答えのあるはずの盤面はすべて、ないはずの盤面は間引いて調べる
    B=[x for i,x in enumerate(B) if algo(*x) is not None or i%7==0]
    from concurrent.futures import ThreadPoolExecutor
    items=['sh ('+call[w].format(a=a,b=b,m=m,n=n)+')' for w,a,b,m,n in T]+[f'((build {a} {b} {m} {n}).map sh).getD "none"' for a,b,m,n in B]
    J=4; parts=[items[i::J] for i in range(J)]
    with ThreadPoolExecutor(J) as ex: rs=list(ex.map(lambda x:lean(L,x),parts))
    R=[None]*len(items)
    for i in range(J): R[i::J]=rs[i]
    bad=0; cnt={}
    for x,r in zip(T,R):
        cnt[x[0]]=cnt.get(x[0],0)+1
        try: s=run(P,*x)
        except gen.Bad as e: s=e
        if s!=r: bad+=1; print('表 6 と違う',x) if bad<9 else None
    nT=len({x[1:] for x in T}); print('表 6 と Lean:',nT,'個の盤面、場合との組で',len(T),'通り',cnt)
    some=same=0
    for (a,b,m,n),r in zip(B,R[len(T):]):
        S=algo(a,b,m,n); c=Count.placed
        if (S is None)!=(r is None): bad+=1; print('答えの有無が違う',a,b,m,n); continue
        if S is None: continue
        some+=1
        A={(y,x,b,a) if t=='A' else (y,x,a,b) for y,x,t in r[0]}
        ok=(A==S and c==r[1])
        if ok: same+=1
        else: bad+=1; print('build と違う',a,b,m,n)      # 場合の選び方も同じ順なので、違えば食い違い
    print('手順と build:',len(B),'個の盤面、答えのあるもの',some,'個、そのうち敷き詰めと回数まで同じもの',same,'個')
    # README.md (論文と同じフォルダ) の「調べた範囲」に書いた個数
    rd=open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])),'README.md'),encoding='utf-8').read()
    for w in (f'({nT} 個、',f'{len(T)} 通り)',f'{len(B)} 個の盤面',f'敷き詰めのある {some} 個のすべてで'):
        if w not in rd: bad+=1; print('README の個数が違う',w)
    # 本文の第 10.3 節 (検査): 個数は README だけに書き、本文は「すべての盤面で一致した」と書く
    tx=open(sys.argv[1],encoding='utf-8').read()
    if '調べたすべての盤面で一致した' not in tx or re.search(r'(360|388|610|326|302)個',tx): bad+=1; print('本文の第 10.3 節の文が違う')
    # わざと式を誤らせると見つかること
    ctl=0
    for w,key,old,new in [('D','s','Z(1)','Z(0)'),('D','r','Z(1)','Z(2)'),('E','h','Z(1)','Z(0)'),('E','s','Z(1)','Z(2)'),('F','r','Z(1)','Z(0)'),('T','r','Z(1)','Z(0)'),('T','h','Z(8)','Z(6)'),('F','v','Z(3)','Z(2)')]:
        Q={k:dict(v) for k,v in P.items()}; need(old in Q[w][key],'対照の式',w,key,Q[w][key]); Q[w][key]=Q[w][key].replace(old,new)
        hit=False
        for x,r in zip(T,R):
            if x[0]!=w: continue
            try: hit|=run(Q,*x)!=r
            except gen.Bad: hit=True
            if hit: break
        ctl+=hit
        if not hit: bad+=1; print('わざと誤らせた式を見逃す',w,key)
    for old,new in [('$ab\\mid m$ & $D$','$ab\\mid n$ & $D$'),('$a\\mid m$, $b\\mid n$ & $E$','$b\\mid m$, $a\\mid n$ & $E$'),('$n\\ge8$ &','$n\\ge6$ &'),('$2\\nmid n$）','$2\\mid n$）'),('$\\xi(n)<b$ なら $F_1$','$\\xi(n)\\le b$ なら $F_1$')]:
        k=tex.index('\\label{tab:algo}'); need(old in tex[k:],'対照の文面',old)
        try: plan(tex[:k]+tex[k:].replace(old,new,1)); bad+=1; print('わざと誤らせた条件を見逃す',old)
        except gen.Bad: ctl+=1
    # 付録 C に載せた出力: EvalExample.lean を実行し直して、記録 (logs/eval_example.log) と比べる。論文の枠と記録の照合は lean_check.py
    p=subprocess.run(['lake','env','lean','EvalExample.lean'],cwd=L,capture_output=True,text=True)
    if p.returncode or p.stdout.strip()!=open(os.path.join(L,'logs','eval_example.log'),encoding='utf-8').read().strip(): bad+=1; print('EvalExample.lean の出力が記録と違う')
    else: print('EvalExample.lean の出力は記録と同じ')
    print('わざと誤らせた式と条件',ctl,'通りを見つけた'); print('食い違い',bad); sys.exit(bool(bad))
