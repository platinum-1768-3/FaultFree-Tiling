"""依存グラフ (figs/dep.tex) の矢印と、論文の証明中の \\ref を突き合わせる。実行例: python3 dep_check.py faultfree_tiling_paper.tex figs

見るのは参照の有無だけである。番号を書かずに使っている主張がないこと、参照した主張を実際に使っていることは、人が読んで確かめる必要がある。

三つ目の引数に Lean のフォルダを与えると (python3 dep_check.py faultfree_tiling_paper.tex figs ../brick_faultfree_lean)、
図の矢印を、Lean の定理どうしの実際の依存関係 (DepGraph.lean の出力の記録 logs/dep_graph.log) とも比べる。
論文の証明と Lean の証明は組み立てが少し違うので、図の矢印を lean_view の前の説明のとおりに読みかえてから比べる。"""
import re,sys
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
if len(sys.argv) not in (3,4): sys.exit('使い方: python3 dep_check.py faultfree_tiling_paper.tex figs [../brick_faultfree_lean]')
P=r'\((?![-\d., ]+\))([^)]*)\)'   # 節点の名前 (途中の点の座標は読みとばす)
def main(tex,dep):
    err=[]; tex=re.sub(r'(?<!\\)%.*','',tex); dep=re.sub(r'(?<!\\)%.*','',dep)
    K=r'(?:thm|lem|prop|cor|rem):[^}]*'
    # 証明ごとに、そこで参照している番号つきの主張を集める (例は除く)
    refs=set(); proved=set()
    for m in re.finditer(r'\\begin\{proof\}(\[[^\n]*\])?(.*?)\\end\{proof\}',tex,re.S):
        t=re.search(r'\\ref\{(%s)\}'%K,m[1])[1] if m[1] else re.findall(r'\\label\{(%s)\}'%K,tex[:m.start()])[-1]
        proved.add(t); refs|={(r,t) for r in re.findall(r'\\ref\{(%s)\}'%K,m[2]) if r!=t}
    # 図の節点、枠、矢印
    nm=lambda s:s.split('.')[0].strip()
    nodes=dict((a,b) for a,b in re.findall(r'\\node\[[nr]\]\s*\(([^)]*)\)[^{]*\{[^\\]*\\ref\{([^}]*)\}',dep))
    for a,b in nodes.items():
        if a!=b.replace(':','-'): err.append(f'節点の名前と番号が違う: {a} {b}')
    fit={g:re.findall(r'\(([^)]*)\)',f) for f,g in re.findall(r'fit=((?:\([^)]*\))+)\]\s*\(([^)]*)\)',dep)}
    draws=re.findall(r'\\draw\[->[^\]]*\]([^;]*);',dep); drawn=[]
    if len(draws)!=dep.count('\\draw') or '\\path' in dep: err.append('読めない線がある')
    for d in draws:
        p=[nm(x) for x in re.findall(P,d)]
        if len(p)!=2: err.append('読めない矢印: '+d); continue
        for x in fit.get(p[0],[p[0]]):
            if x not in nodes or p[1] not in nodes: err.append('節点がない: '+d); continue
            drawn.append((nodes[x],nodes[p[1]]))
    if len(drawn)!=len(set(drawn)): err.append('同じ矢印が二本ある')
    drawn=set(drawn)
    for e in sorted(refs-drawn): err.append('証明で参照しているが矢印がない: %s -> %s'%e)
    for e in sorted(drawn-refs): err.append('矢印があるが証明に参照がない: %s -> %s'%e)
    for t in sorted(set(nodes.values())-{x for e in drawn for x in e}): err.append('矢印のない箱: '+t)
    for t in sorted(proved-set(nodes.values())): err.append('証明のある主張が図にない: '+t)
    # 循環がないこと
    left=set(nodes.values()); 
    while True:
        s={x for x in left if not any(b==x and a in left for a,b in drawn)}
        if not s: break
        left-=s
    if left: err.append('循環がある: '+' '.join(sorted(left)))
    return len(nodes),len(drawn),len(refs),err,drawn,{g:[nodes[x] for x in v if x in nodes] for g,v in fit.items()}
tex=open(sys.argv[1],encoding='utf8').read(); dep=open(sys.argv[2]+'/dep.tex',encoding='utf8').read()
n,d,r,err,drawn,groups=main(tex,dep)
# 失敗すべきときに失敗することの確認: 矢印を一本ずつ消す、一本ずつ逆向きにする、余分な矢印を一本ずつ足す
lines=[l for l in dep.split('\n') if l.startswith('\\draw[->')]; tests=0
def must_fail(new,what):
    global tests
    tests+=1
    if new==dep or not main(tex,new)[3]: err.append('検査が見逃す: '+what)
for l in lines:
    p=re.findall(P,l); must_fail(dep.replace(l+'\n','',1),'消した '+l)
    must_fail(dep.replace(l,'\\draw[->] (%s)--(%s);'%(p[1],p[0]),1),'逆向き '+l)
names=re.findall(r'\\node\[[nr]\]\s*\(([^)]*)\)',dep); have=set()
fit={g:re.findall(r'\(([^)]*)\)',f) for f,g in re.findall(r'fit=((?:\([^)]*\))+)\]\s*\(([^)]*)\)',dep)}
for l in lines:
    p=[x.split('.')[0] for x in re.findall(P,l)]; have|={(x,p[1]) for x in fit.get(p[0],[p[0]])}
for x in names:
    for y in names:
        if x!=y and (x,y) not in have: must_fail(dep.replace(lines[0],lines[0]+'\n\\draw[->] (%s)--(%s);'%(x,y),1),'余分 %s %s'%(x,y))
# ---- Lean の依存関係との照合 (三つ目の引数があるとき) ----
# 図の矢印 (論文の証明の組み立て) を、Lean の証明の組み立てに読みかえる規則。N と S は、図の破線の枠に当たる
# Lean のまとめの定理 (necessity と、sufficiency, sufficiency_of_lt) である。
#  (1) 枠の中の命題から定理 thm:main への矢印は、命題からまとめの定理 (N, S) へ、まとめの定理から thm:main へ、の二段にする。
#  (2) thm:main から cor:nontrivial への矢印は、N と S から cor:nontrivial への矢印にする
#      (Lean は系を主定理を経由せずに導く。論文の第 10.2 節)。
#  (3) lem:bound から prop:one への矢印は、lem:bound から S へ、S から prop:one へ、の二段にする (命題 6.3 の、条件から基本形の形を
#      出す部分は、Lean ではまとめの定理 sufficiency_of_lt の中にあり、論文の形の proposition_6_3 はそこから導く)。
def lean_view(drawn,groups):
    E=set()
    for x,y in drawn:
        g=[k for k,v in groups.items() if x in v]
        if y=='thm:main' and g: E|={(x,g[0]),(g[0],y)}
        elif (x,y)==('thm:main','cor:nontrivial'): E|={(k,y) for k in groups}
        elif (x,y)==('lem:bound','prop:one'): E|={(x,'S'),('S',y)}
        else: E.add((x,y))
    return E
def lean_edges(log):
    E=set(); tgt={}
    for l in log.split('\n'):
        m=re.fullmatch(r'(\S+) (\S+) <- ?(.*)',l)
        if not m: continue
        tgt.setdefault(m[1],set()).add(m[2])
        E|={(x.split('/')[0],m[1]) for x in m[3].split(', ') if x and x.split('/')[0]!=m[1]}
    return E,tgt
def table9(tex):
    """表 9 から、定理・補題・命題・系の行の Lean の定理名を読む。"""
    t=tex[tex.index('\\label{tab:corr}'):]; t=t[:t.index('\\end{longtable}')]; cur=None; out={}
    for row in t.split('\n'):
        c=row.split('&')
        if len(c)<2: continue
        m=re.match(r'\s*(?:定理|補題|命題|系)\\ref\{([^}]*)\}',c[0])
        if m: cur=m[1]
        elif c[0].strip(): cur=None
        if cur: out.setdefault(cur,set()).update(x.replace('\\_','_') for x in re.findall(r'\\code\{([^}]*)\}',c[1]))
    return out
def lean_cmp(tex,drawn,groups,log,src):
    e=[]; LE,tgt=lean_edges(log); FE=lean_view(drawn,groups)
    if set(groups)!={'N','S'}: e.append('図の破線の枠が N と S でない')
    for x,y in sorted(FE-LE): e.append('図にあるが Lean の依存にない: %s -> %s'%(x,y))
    for x,y in sorted(LE-FE): e.append('Lean の依存にあるが図にない: %s -> %s'%(x,y))
    t9=table9(tex); nodes={x for a in drawn for x in a}
    if set(t9)!=nodes or set(tgt)!=nodes|{'N','S'}: e.append('表 9、図、DepGraph.lean の主張が合わない: %s'%sorted((set(t9)^nodes)|(set(tgt)^(nodes|{'N','S'}))))
    for k,v in sorted(t9.items()):
        for x in sorted(v-tgt.get(k,set())):
            if not (x=='sufficiency_of_lt' and k=='prop:one' and x in tgt.get('S',())): e.append('表 9 の定理が DepGraph.lean の %s にない: %s'%(k,x))
    # 記録が DepGraph.lean の表と合っていること (定理名の全体)
    names=re.findall(r'``BrickFaultFree\.([\w.]+)',src[src.index('def targets'):src.index('def inLibrary')])
    if sorted(names)!=sorted(x for v in tgt.values() for x in v): e.append('logs/dep_graph.log の定理名が DepGraph.lean の表と違う')
    return len(LE),len(FE),sum(len(v) for v in t9.values()),e
print('図の主張',n,'矢印',d,'証明中の参照',r,'わざと間違えた図の試験',tests,'回')
if len(sys.argv)==4:
    L=sys.argv[3]; log=open(L+'/logs/dep_graph.log',encoding='utf8').read(); src=open(L+'/DepGraph.lean',encoding='utf8').read()
    nl,nf,nt,e2=lean_cmp(tex,drawn,groups,log,src); err+=e2; t2=0
    # 失敗すべきときに失敗することの確認: 記録から依存を一つずつ消す、図の矢印を一本ずつ消す
    for x,y in sorted(lean_edges(log)[0]):
        bad='\n'.join(re.sub(r'(?:(?<=<- )|, )%s/[\w.]+'%re.escape(x),'',l) if l.startswith(y+' ') else l for l in log.split('\n')); t2+=1
        if not lean_cmp(tex,drawn,groups,bad,src)[3]: err.append('検査が見逃す: 記録から消した %s -> %s'%(x,y))
    for a in sorted(drawn):
        t2+=1
        if not lean_cmp(tex,drawn-{a},groups,log,src)[3]: err.append('検査が見逃す: 図から消した %s -> %s'%a)
    print('Lean の依存 (主張とまとめの定理のあいだ)',nl,'本、図の矢印を読みかえたもの',nf,'本、表 9 の定理名',nt,'個、わざと間違えた試験',t2,'回')
for e in err: print('NG',e)
print('食い違い',len(err)); sys.exit(bool(err))
