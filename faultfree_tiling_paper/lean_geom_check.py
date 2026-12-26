"""論文の表 2--5 と図 (依存グラフを除く) を、Lean の def の式と突き合わせる。見るのはブロックの配置だけで、
図の番号、斜線、目盛り、色のついた線は見ない (それらは、gen.py と fig8_overlay.py で図を作り直して比べる。../run_checks.py がそうする)。実行例: python3 lean_geom_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean figs"""
import re,sys
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
if len(sys.argv)!=4: sys.exit('使い方: python3 lean_geom_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean figs')
from math import gcd
tex=open(sys.argv[1],encoding='utf-8').read(); L=sys.argv[2]+'/BrickFaultFree/'; FG=sys.argv[3]+'/'
def leandef(f,name):
    s=open(L+f,encoding='utf-8').read(); s=s[s.index('def '+name+' '):]; s=s[s.index(':=')+2:]; s=s[:s.index('\n\n')]
    out=[]
    for p in re.split('∪',s):
        p=p.strip()
        if p.startswith('(fill'): p=p[1:]
        if p.count(')')>p.count('('): p=p[:-1]
        m=re.match(r'\s*fill\s+(\S+)\s+(\S+)\s+(true|false)\s+(.*)$',p.strip(),re.S); arg=re.findall(r'\((?:[^()]|\([^()]*\))*\)|\S+',m.group(4))
        if len(arg)!=4: sys.exit('Lean の fill の引数が 4 個でない: %s'%arg)
        out.append((m.group(1),m.group(2),m.group(3)=='true',arg))
    return out
def fill(a,b,rot,y,x,p,q):
    h,w=(b,a) if rot else (a,b)
    return {(y+h*i,x+w*j,rot) for i in range(p) for j in range(q)}
def ev(e,env):
    e=re.sub(r'\bas\b','(a*s)',e.replace('n_0','n0').replace('m_0','m0')).replace(')c',')*c').replace('qc','q*c').replace(')b',')*b')
    e=re.sub(r'(\d)([a-z(])',r'\1*\2',e.replace(' ',''))
    # 原稿と Lean のソースから取り出した文字列を式として計算するので、数字、決まった文字、+ - * ( ) だけであることを先に確かめる
    if not re.fullmatch(r'[0-9a-z+\-*()]*',e) or not set(re.findall(r'[a-z][a-z0-9]*',e))<=set(env): sys.exit('式として読めない文字列: %r'%e)
    return eval(e,{'__builtins__':{}},dict(env))
def lean_rects(d,env):
    r=[]
    for A,B,rot,arg in d:
        a,b=ev(A,env),ev(B,env); y,x,p,q=[ev(t,env) for t in arg]; h,w=(b,a) if rot else (a,b)
        r.append((rot,x,x+w*q,y,y+h*p))
    return r
def table(lab,sym):
    t=tex[tex.index('\\label{'+lab+'}'):]; t=t[:t.index('\\end{tabular}')]; d={}
    for m in re.finditer(r'\$'+sym+r'_\{?(\d+)\}?\$&\$\\([AB])\$&\$\\ro\{([^}]*)\}\{([^}]*)\}\$&\$\\ro\{([^}]*)\}\{([^}]*)\}\$',t): d[int(m.group(1))]=(m.group(2)=='A',)+m.groups()[4:6]+m.groups()[2:4]   # 表は行、列の順
    return [d[i] for i in sorted(d)]
def pap_rects(t,env): return [(r[0],)+tuple(ev(e,env) for e in r[1:]) for r in t]
bad=0;cnt=0
def rot(p,W,H): return [(t,W-x1,W-x0,H-y1,H-y0) for t,x0,x1,y0,y1 in p]
def cmp(name,lab,sym,f,dn,envs,n,half=None):   # half: 180 度回したものも使う長方形の数 (F1, F2)。残りは中央の一つ
    global bad,cnt
    d=leandef(f,dn); t=table(lab,sym)
    if not (len(t)==(half+1 if half else n) and len(d)==n): sys.exit('%s: 長方形の個数が違う (表 %d、Lean %d)'%(name,len(t),len(d)))
    for env,envp in envs:
        cnt+=1; l,p=lean_rects(d,env),pap_rects(t,envp)
        if half: p+=rot(p[:half],2*env['b']+env.get('c',env['b']),3*env['b'])
        if l!=p: bad+=1; print('不一致',name,env,[ (i+1,x,y) for i,(x,y) in enumerate(zip(l,p)) if x!=y][:3])
    print(name,'長方形',n,'個、並び順も一致' if not bad else 'NG')
pairs=[(a,b) for b in range(3,14) for a in range(2,b) if gcd(a,b)==1]
ED=[(dict(a=a,b=b,c=a*b,k=q,s=s),dict(a=a,b=b,c=a*b,q=q,s=s,n0=a*b+a+b+a*s)) for a,b in pairs for q in (3,4,5) for s in range(4)]
EE=[(dict(a=a,b=b,c=a*b,s=s),dict(a=a,b=b,c=a*b,s=s,m0=2*a*b+a+a*s)) for a,b in pairs for s in range(5)]
cmp('D','tab:D','P','BaseD.lean','baseD',ED,11); cmp('E','tab:E','Q','CaseII.lean','baseE',EE,11)
cmp('F1','tab:F1','R','CaseOne.lean','baseF1',[(dict(b=b,c=e),dict(b=b,e=e)) for b in range(2,14) for e in range(1,b)],11,5)
cmp('F2','tab:F2','S','CaseOne.lean','baseF2',[(dict(b=b),)*2 for b in range(3,14)],13,6)
# 図
def fig(f):
    s=open(FG+f,encoding='utf-8').read(); out=set()
    for c,x,y,x2,y2 in re.findall(r'\\filldraw\[brick,fill=col([AB])(?:!45)?\] \((\d+),(\d+)\) rectangle \((\d+),(\d+)\)',s): out.add((int(y),int(x),c=='A',int(y2)-int(y),int(x2)-int(x)))
    if len(out)!=s.count('\\filldraw'): out.add((-1,-1,True,-1,-1))   # 読めないブロックか、重ねて描いたブロックがある
    return out
def lits(name,f='CaseTwo.lean'):
    s=open(L+f,encoding='utf-8').read(); s=s[s.index('def '+name+' '):]; s=s[:s.index('}')]
    return {(int(r),int(c),k=='true') for r,c,k in re.findall(r'⟨(\d+), (\d+), (true|false)⟩',s)}
def full(d,env):
    o=set()
    for A,B,rot,arg in d: o|=fill(ev(A,env),ev(B,env),rot,*[ev(t,env) for t in arg])
    return o
def check(T,a,b,m,n):
    g=[[0]*n for _ in range(m)]
    for y,x,r in T:
        h,w=(b,a) if r else (a,b)
        for i in range(y,y+h):
            for j in range(x,x+w): g[i][j]+=1
    til=all(v==1 for q in g for v in q)
    V=[k for k in range(1,n) if not any(x<k<x+(a if r else b) for y,x,r in T)]; H=[k for k in range(1,m) if not any(y<k<y+(b if r else a) for y,x,r in T)]
    return til,V,H,len(T)
DD=lambda k,s:full(leandef('BaseD.lean','baseD'),dict(a=2,b=3,c=6,k=k,s=s))
DE=lambda s:full(leandef('CaseII.lean','baseE'),dict(a=2,b=3,c=6,s=s))
for f,a,b,m,n,ref in [('d65.tex',1,2,6,5,full(leandef('CaseOne.lean','baseF1'),dict(b=2,c=1))),('d68.tex',1,2,6,8,lits('fig68')),('D0.tex',2,3,18,11,DD(3,0)),('D.tex',2,3,24,13,DD(4,1)),('E0.tex',2,3,14,15,DE(0)),('E.tex',2,3,18,15,DE(2)),('F1.tex',1,4,12,10,full(leandef('CaseOne.lean','baseF1'),dict(b=4,c=2))),('F2.tex',1,4,12,12,full(leandef('CaseOne.lean','baseF2'),dict(b=4))),('ex3.tex',2,3,24,13,DD(4,1)),('ex4.tex',2,3,24,16,lits('fig8','Figures.lean')),('ex5.tex',2,3,24,16,lits('fig8','Figures.lean')),('d66.tex',1,2,6,6,lits('fig66','Figures.lean'))]:
    F=fig(f); szok=all((h,w)==((b,a) if r else (a,b)) for y,x,r,h,w in F); T={t[:3] for t in F}; same=T==ref
    til,V,H,cnt_b=check(T,a,b,m,n); fine=til and V==([2] if f=='d66.tex' else []) and not H   # d66 だけは縦線 2 が切れ目
    if not szok or not fine or T!=ref: bad+=1
    print(f,'寸法',szok,'Leanの集合と一致',same,'(敷き詰め,縦切れ目,横切れ目,枚数)',(til,V,H,cnt_b))
# 図 3 と図 4 (tex の中に直接描いた図): 描いたブロックを読み取り、Lean の fig3, fig4 と比べる
def draw(s):         # \\filldraw ... rectangle +(幅,高さ) か rectangle (x2,y2)。\\foreach は繰り返しをほどく
    out=[]
    for m in re.finditer(r'((?:\\foreach \\[xy] in \{[^}]*\} )*)\\filldraw\[brick,fill=col([AB])\] \(([^,]*),([^)]*)\) rectangle (\+?)\(([^,]*),([^)]*)\);',s):
        envs=[{}]
        for v,xs in re.findall(r'\\foreach \\([xy]) in \{([^}]*)\}',m[1]): envs=[dict(e,**{v:int(x)}) for e in envs for x in xs.split(',')]
        for e in envs:
            q=[e[z[1]] if z[0]=='\\' else int(z) for z in (m[3],m[4],m[6],m[7])]; w,h=(q[2],q[3]) if m[5] else (q[2]-q[0],q[3]-q[1]); out.append((m[2]=='A',q[1],q[0],h,w))
    return out
def cols(rs,a,b):    # 長方形を格子に分ける
    o=set()
    for r,y,x,h,w in rs:
        H,W=(b,a) if r else (a,b)
        if h%H or w%W: return None
        o|={(y+i,x+j,r) for i in range(0,h,H) for j in range(0,w,W)}
    return o
def seams(s,rs):     # 図 4 で長方形の中に描いた横の区切り線が、継ぎ目の位置にすべてあるか
    got=set()
    for m in re.finditer(r'(?:\\foreach \\y in \{([^}]*)\} )?\\draw\[brick\] \((\d+),(\\y|\d+)\)--\((\d+),(\\y|\d+)\);',s):
        if m[3]!=m[5]: return False
        for y in ([int(v) for v in m[1].split(',')] if m[1] else [int(m[3])]): got.add((y,int(m[2]),int(m[4])))
    want={(k,x,x+w) for r,y,x,h,w in rs for k in range(y+(3 if r else 2),y+h,3 if r else 2)}
    return got==want and s.count('draw[brick')-s.count('filldraw[brick')==len(re.findall(r'\\draw\[brick\] \(\d+,(?:\\y|\d+)\)--\(',s)) and s.count('filldraw')==len(re.findall(r'\\filldraw\[brick,fill=col[AB]\]',s))
g3=tex[:tex.index('\\label{fig:band}')]; g3=g3[g3.rindex('\\begin{tikzpicture}'):]; F3=cols(draw(g3),2,3)
r3=lits('fig3','Figures.lean'); ok3=F3==r3 and g3.count('filldraw')==len(re.findall(r'\\filldraw\[brick,fill=col[AB]\]',g3)) and '\\draw[dashed,line width=1.2pt,red!80!black] (6,-.5)--(6,7.6);' in g3
bad+=not ok3; print('図 3',ok3,len(r3),'枚')
g4=tex[:tex.index('\\label{fig:surgery}')]; g4=g4[g4.rindex('\\begin{tikzpicture}'):]; i=g4.index('\\begin{scope}[xshift')
L4,R4=draw(g4[:i]),draw(g4[i:]); r4=lits('fig4','Figures.lean')
ok4=cols(R4,2,3)==r4 and cols(L4,2,3)=={(4,3,True),(7,3,True)} and seams(g4[:i],L4) and seams(g4[i:],R4) and '(0,0) rectangle (5,12);' in g4[:i] and '\\draw[line width=.9pt] (0,0) rectangle (8,12);' in g4[i:] and '\\draw[dashed,line width=.8pt] (6,0)--(6,12);' in g4[i:]; bad+=not ok4; print('図 4',ok4,len(r4),'枚')
print('食い違い',bad,'比較',cnt); sys.exit(bool(bad))
