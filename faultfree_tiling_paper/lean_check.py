"""論文 (tex) と Lean の文字の上での照合。隠れた仮定は文字の照合では見つからないので、
brick_faultfree_lean/StatementCheck.lean (論文と同じ文面を Lean 自身に確かめさせるファイル) と合わせて使う。実行例: python3 lean_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean
番号のない主張の一覧は、論文と同じフォルダの unnumbered_claims.md から読む。
台湾の作品との対応 (論文の第 9.4 節) は、../brick_faultfree_lean と並べて置いた ../twsf_030407_lean の README.md の
「本研究の論文との対応」の節から読み、定理名をそのソースと公理の記録で確かめる。"""
import re,sys,glob,os
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする
if len(sys.argv)!=3: sys.exit('使い方: python3 lean_check.py faultfree_tiling_paper.tex ../brick_faultfree_lean')
tex=open(sys.argv[1],encoding='utf-8').read(); L=sys.argv[2]
src={os.path.basename(f)[:-5]:open(f,encoding='utf-8').read() for f in glob.glob(L+'/BrickFaultFree/*.lean')}
err=[]
norm=lambda t:re.sub(r'\s+',' ',re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',t,flags=re.S))).strip()   # 先に /- -/、次に -- を消す
allsrc=norm('\n'.join(src.values())); sc=open(L+'/StatementCheck.lean',encoding='utf-8').read(); st=norm(sc)
# StatementCheck.lean 自身が弱められていないか
if re.findall(r'^[ \t]*variable.*$',sc,re.M)!=['variable {a b m n : ℕ}']: err.append('StatementCheck の variable が違う')
if re.search(r'\b(sorry|axiom|native_decide)\b',st): err.append('StatementCheck に sorry などがある')
if 'theorem minimal_board_iff ' not in st or 'example (β : Brick) : β = ⟨β.row, β.col, β.rot⟩ := rfl' not in st: err.append('StatementCheck の検査が欠けている')
# 引用した定義の直後に来てよい語 (これ以外なら、ソースの定義に続きがある)
NEXT=r' (def|abbrev|theorem|lemma|instance|structure|deriving|end|namespace|section|variable|private|example)\b'
# 1. 引用コード
blocks=re.findall(r'\\begin\{lean\}(?:\[.*?\])?\n(.*?)\\end\{lean\}',tex,re.S); n=0
for b in blocks:
    if b.startswith('lake '): continue   # コマンドの例
    for d in re.split(r'\n\n',b.strip()):
        n+=1; d=norm(d)
        i=allsrc.find(d)
        if i<0: err.append('引用コードがソースにない: '+d[:70]); continue
        def ends(s,i,stop):   # 引用の終わりが、宣言の終わりと一致するか
            nxt=s[i+len(d):i+len(d)+120]
            return nxt.startswith(' :=') if d.startswith('theorem') else bool(re.match(stop,nxt))
        if not ends(allsrc,i,NEXT): err.append('引用の終わりが宣言の終わりと違う: '+d[:50]+' →'+allsrc[i+len(d):i+len(d)+20])
        # 同じ文面が StatementCheck.lean にもあるか
        if d.startswith('structure'):
            if d!='structure Brick where row : ℕ col : ℕ rot : Bool' or 'abbrev Brick := BrickFaultFree.Brick' not in st: err.append('StatementCheck と違う: '+d[:50])
            continue
        nm=d.split()[1]; j=st.find(d)
        if j<0 or not ends(st,j,' example : @'+re.escape(nm)+' = @BrickFaultFree.'+re.escape(nm)+' := rfl'): err.append('StatementCheck にない: '+d[:50])
        elif d.startswith('theorem') and not st[j+len(d):].startswith(' := BrickFaultFree.'+nm+' '): err.append('StatementCheck の証明が違う: '+nm)
# 引用しているはずの定義と定理が、そろっているか
Q=re.findall(r'^(?:theorem|def|abbrev|structure) (\S+)','\n'.join(b for b in blocks if not b.startswith('lake ')),re.M)
W=[x for x in re.findall(r'^(?:theorem|def|abbrev) (\S+)',sc,re.M) if x not in ('Layout','build')]+['Brick'] if 'Brick' not in re.findall(r'^abbrev (\S+)',sc,re.M) else [x for x in re.findall(r'^(?:theorem|def|abbrev) (\S+)',sc,re.M) if x not in ('Layout','build')]
if set(Q)!=set(W) or len(Q)!=len(set(Q)): err.append(f'引用の過不足: {set(Q)^set(W)}')
print('引用コード',n,'件')
# 2. 対応表
def tabl(lab):
    x=tex[tex.index('\\label{'+lab+'}'):]; return x[x.index('\\endhead'):x.index('\\end{longtable}')]
t=tabl('tab:corr')   # 番号をつけた主張の表 (論文の表 9)
# 番号のない主張の一覧 (unnumbered_claims.md)。「| 箇所 | `定理` | `ファイル` |」の行を、表 9 の行と同じ形に直して調べる
um=open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])),'unnumbered_claims.md'),encoding='utf-8').read()
urows=[l.strip().strip('|').split('|') for l in um.splitlines() if l.startswith('| ') and '`' in l]
if len(urows)<30 or any(len(c)!=3 for c in urows): err.append('unnumbered_claims.md の表が読めない')
t2=''.join('%s & %s & %s\\\\'%tuple(re.sub(r'`([^`]*)`',lambda m:'\\code{'+m[1]+'}',c) for c in r) for r in urows if len(r)==3)
srcx=dict(src)
rows=[r for x in (t,t2) for r in re.split(r'\\\\\*?',x) if '&' in r]; names=[];last=None
for r in rows:
    c=r.split('&'); nm=re.findall(r'\\code\{([^}]*)\}',c[1]); fl=re.findall(r'\\code\{([^}]*)\}',c[2]) if len(c)>2 else last
    last=fl or last
    for k in nm:
        names.append(k); hit=[f for f in srcx if re.search(r'theorem '+re.escape(k)+r'(?![\w.\'])',srcx[f])]
        if not hit: err.append('定理がない: '+k)
        elif hit[0] not in last: err.append(f'ファイル違い: {k} 実際 {hit} 表 {last}')
print('対応表',len(rows),'行',len(names),'定理名')
# 3. 番号つきの主張がすべて表にあるか
labs=re.findall(r'\\begin\{(theorem|lemma|proposition|corollary|example|remark)\}(?:\[.*?\])?\\label\{([^}]*)\}',tex)
# 表 9 の定理は、すべてライブラリの中にある (ライブラリの外を表す † の印は、もう使わない)
if 'dagger' in t: err.append('表 9 に † が残っている')
for k in ('build_cost','build_spec','build_isSome_iff','minimal_board_iff','hasFaultFreeTiling_iff_all','dvd_of_rect_partition','pillar_bottom','pillar_bottom_new','right_column_A','pillar_rows','pillar_upper','other_case'):
    if k not in names: err.append('表に定理がない: '+k)
for k,l in labs:
    if '\\ref{'+l+'}' not in t: err.append('表に行がない: '+l)
print('番号つきの主張',len(labs),'件')
# 4. 公理の記録
ax=open(L+'/logs/axioms.log',encoding='utf-8').read(); ac=open(L+'/AxiomCheck.lean',encoding='utf-8').read()
recs={}
for k,v in re.findall(r"'BrickFaultFree\.(\S+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])",ax):
    recs[k]=set(re.findall(r'[\w.]+',v.split('[')[1])) if '[' in v else set()
    if not recs[k]<={'propext','Classical.choice','Quot.sound'}: err.append('標準以外の公理: '+k)
for k in names:
    if k not in recs: err.append('公理の記録がない: '+k)
nax=len(recs); npr=len(re.findall(r'^#print axioms \w',ac,re.M))
print('公理の記録',nax,'AxiomCheck',npr)
if nax!=npr or f'{nax} 個に' not in re.sub(r'\s+',' ',open(L+'/README.md',encoding='utf-8').read()): err.append('公理の件数が README と違う')
# 5. 件数
nf=len(src); nl=sum(open(f,encoding='utf-8').read().count('\n') for f in glob.glob(L+'/BrickFaultFree/*.lean')+[L+'/BrickFaultFree.lean'])
job=re.search(r'\((\d+) jobs\)',open(L+'/logs/build.log',encoding='utf-8').read()).group(1)
print('ファイル',nf,'行',nl,'ジョブ',job)
if set(re.findall(r'(\d+)個のファイル',tex))!={str(nf)}: err.append('ファイル数')
rd=open(L+'/README.md',encoding='utf-8').read()
if not set(re.findall(r'(\d+)ジョブ',tex))<={job} or set(re.findall(r'(\d+) (?:ジョブ|jobs)',rd))!={job}: err.append('ジョブ数')
# 検査した宣言の個数 (記録、README、本文)
nd=re.search(r'(\d+) 個の宣言',open(L+'/logs/axioms.log',encoding='utf-8').read()).group(1)
print('宣言',nd)
if not set(re.findall(r'(\d+)個の宣言',tex))<={nd}: err.append('宣言の個数が本文と違う')
if set(re.findall(r'(\d{4}) 個',rd))!={nd}: err.append('宣言の個数が README と違う')
# README に書いた名前がソースにあるか (アンダースコアを含むもの)
for k in set(re.findall(r'`([A-Za-z][\w.\']*_[\w.\']*)`',rd)):
    if not re.search(r'\b'+re.escape(k.split('.')[-1])+r'(?![\w\'])',allsrc+' '+open(L+'/EvalExample.lean',encoding='utf-8').read()) and k not in ('native_decide',) and not k.startswith('brick_') and not k.endswith(('.py','.md')): err.append('README の名前がソースにない: '+k)
if not any(abs(int(x)-nl)<=60 for x in re.findall(r'約(\d+)行',tex)): err.append(f'行数 {nl}')
for w in ('sorry','native_decide','axiom '):
    for f,s in src.items():
        if re.search(r'\b'+w,norm(s)): err.append(w+' がある: '+f)
# 表 8 の「存在」の行、例の回数、定理の個数
row=re.search(r'\n存在 &([^\\]*)\\\\',tex); v=[int(x) for x in row.group(1).split('&')]; ls=[int(x) for x in re.search(r'\n\$L\$ &([^\\]*)\\\\',tex).group(1).split('&')]
br=[(int(a),int(b)) for a,b in re.findall(r'\$(\d)\\times(\d)\$',re.search(r'\nブロック &([^\n]*)\\\\',tex).group(1))]
cb={(int(a),int(b)):(int(l),int(c)) for a,b,l,c in re.findall(r'countBoards (\d) (\d) (\d+) = (\d+)',allsrc)}
if {k:(l,c) for k,l,c in zip(br,ls,v)}!=cb: err.append(f'表 8 が Lean と違う: {cb}')
k=re.search(r'build 4 6 48 32 = some \(scaleT 2 fig8, (\d+)\)',allsrc).group(1)
if f'回数 ${k}$' not in tex: err.append('例の回数が Lean と違う')
nt=len(re.findall(r'^(?:@\[\w+\] |scoped |protected |private )*(?:theorem|lemma) ','\n'.join(src.values()),re.M)); print('定理',nt,'表 8',len(cb),'列')
if f'定理は {nt} 個' not in open(L+'/README.md',encoding='utf-8').read(): err.append(f'定理の個数が README と違う: {nt}')
# 6. 台湾の作品の形式化 (別のプロジェクト twsf_030407_lean)。その README.md の「本研究の論文との対応」の節と、
#    論文の第 9.4 節 (台湾の科学展の作品) に書いた定理名が、そのソースと公理の記録にあるか
tn=set()
if '\\label{sec:twsf}' in tex:
    TW=L+'/../twsf_030407_lean'
    tsrc=norm('\n'.join(open(f,encoding='utf-8').read() for f in glob.glob(TW+'/Twsf030407/*.lean'))); tax=open(TW+'/logs/axioms.log',encoding='utf-8').read()
    sec=tex[tex.index('\\label{sec:twsf}'):tex.index('\\label{sec:known}')]
    trd=open(TW+'/README.md',encoding='utf-8').read(); h='## 本研究の論文との対応'
    if trd.count(h)!=1: err.append('台湾の作品の README に、論文との対応の節がない'); tsec=''
    else: tsec=trd[trd.index(h)+len(h):]; tsec=tsec[:tsec.index('\n## ')]
    tn={k for k in re.findall(r'\\code\{([A-Za-z_0-9.]+)\}',sec) if not k.endswith('.md')}-{'twsf_030407_lean','sorry','native_decide'}
    tn|={k for k in re.findall(r'`([A-Za-z][A-Za-z0-9_]*)`',tsec) if re.search(r'[0-9_]',k) and k not in ('brick_faultfree_lean','twsf_030407_lean')}
    if len(tn)<20: err.append('台湾の作品の定理名が少なすぎる: %d'%len(tn))
    for k in sorted(tn):
        if not re.search(r'theorem '+re.escape(k)+r'(?![\w.\'])',tsrc): err.append('台湾の作品の定理がソースにない: '+k)
        mm=re.search(r"'Twsf\."+re.escape(k)+r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",tax)
        if not mm: err.append('台湾の作品の公理の記録がない: '+k)
        elif mm.group(2) and not set(re.findall(r'[\w.]+',mm.group(2)))<={'propext','Classical.choice','Quot.sound'}: err.append('台湾の作品に標準以外の公理: '+k)
    if re.search(r'\b(sorry|native_decide)\b|^axiom ',tsrc,re.M): err.append('台湾の作品のソースに sorry などがある')
    for w in ('27 個','多くて 8 個','多くて 14 個','多くて 6 個','合わせて 6 か所','かかわるのは 3 か所'):
        if w not in tsec: err.append('台湾の作品の README の数字が変わった: '+w)
    for w in ('文面のとおりには成り立たない箇所が六つある','一つは定理6'):
        if w not in sec: err.append('台湾の作品の節の文面が変わった: '+w)
    print('台湾の作品の定理名',len(tn))
# 7. 本文中のコード名
for k in set(re.findall(r'\\code\{([A-Za-z_0-9.]+)\}',tex)):
    if '_' in k and not k.endswith(('.py','.md')) and k not in names and k not in tn and k not in ('native_decide','faultfree_classification')\
        and not re.search(r'\b'+re.escape(k)+r'\b',allsrc) and not os.path.isdir(L+'/../'+k): err.append('本文の名前がソースにない: '+k)
# 8. 付録 C に載せた build 4 6 48 32 の出力 (空白と改行の違いは見ない)
ev=re.search(r'\\begin\{leanout\}\n(.*?)\\end\{leanout\}',tex,re.S)
if not ev: err.append('build の出力の枠がない')
else:
    cmd,_,body=ev.group(1).partition('\n'); sq=lambda s:re.sub(r'\s+','',s)
    evsrc=open(L+'/EvalExample.lean',encoding='utf-8').read(); evlog=open(L+'/logs/eval_example.log',encoding='utf-8').read()
    if cmd.strip() not in evsrc.split('\n'): err.append('build の出力の枠のコマンドが EvalExample.lean にない')
    first=evlog.split('\nsome (')[0]      # 一つ目の #eval の出力
    if sq(body)!=sq(first): err.append('build の出力の枠が logs/eval_example.log と違う')
    if evlog[len(first):].strip().split('\n')!=['some (64, 64)','some true']: err.append('eval_example.log の二つ目と三つ目の出力が違う')
    got=[(int(r),int(cc),o=='true') for r,cc,o in re.findall(r'\((\d+), (\d+), (true|false)\)',body)]
    fg=re.search(r'def fig8 : Finset Brick :=\s*\{(.*?)\}',src['Figures'],re.S).group(1)
    want=sorted((2*int(r),2*int(cc),o=='true') for r,cc,o in re.findall(r'⟨(\d+), (\d+), (true|false)⟩',fg))
    if got!=want or len(got)!=64: err.append('build の出力の一覧が、fig8 を 2 倍にしたものと違う')
    if not re.search(r'\],\s*66\)\s*$',body): err.append('build の出力の回数が 66 でない')
    na=sum(o for _,_,o in got)
    if '縦 $6$、横 $4$）が $%d$ 枚'%na not in tex or '縦 $4$、横 $6$）が $%d$ 枚'%(len(got)-na) not in tex or '一覧は $%d$ 項で'%len(got) not in tex: err.append('build の出力の説明の枚数が違う')
    if any(not(r+(6 if o else 4)<=48 and cc+(4 if o else 6)<=32) for r,cc,o in got) or sum(24 for _ in got)!=48*32: err.append('build の出力が盤面に収まらない')
    print('build の出力',len(got),'枚 (A 型',na,'枚)')
    # 付録 C の本文: 名前を挙げた項が一覧にあること、図 9 の番号が一覧での順番であること
    k=tex.index('\\section{\\texorpdfstring{例\\ref{ex:algo}の'); para=tex[k:tex.index('\\phantomsection\\addcontentsline{toc}{section}{参考文献}')]
    if tex.index('\\begin{leanout}')<k or '\\label{sec:out}' not in para: err.append('build の出力の枠が付録 C にない')
    named=[(int(r),int(cc),o=='true') for r,cc,o in re.findall(r'\\code\{\((\d+), (\d+), (true|false)\)\}',para)]
    if len(named)!=8 or any(t not in got for t in named): err.append('付録 C に挙げた項が一覧にない')
    newb=[t for t in got if t[1]>=26 or (t[1]==22 and not t[2] and t[0]>=36)]
    # 図 9 (figs/overlay.tex): 番号 k のブロックに重ねた項が、一覧の k 番目の項であること。斜線が新しく置いた 14 枚であること
    ov=open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])),'figs','overlay.tex'),encoding='utf-8').read()
    lab=[(int(k),int(r),int(cc),o=='true') for k,r,cc,o in re.findall(r'\\small (\d+)\}\\\\\[-1pt\]\\texttt\{\((\d+), (\d+),\}?(?:\\\\\[-2pt\]\\texttt\{| )(true|false)\)\}',ov)]
    if [(r,cc,o) for _,r,cc,o in sorted(lab)]!=got or [k for k,_,_,_ in sorted(lab)]!=list(range(1,len(got)+1)): err.append('図 9 の番号と項が一覧と違う')
    if '\\input{figs/overlay.tex}' not in para or '\\label{fig:overlay}' not in para: err.append('図 9 が付録 C にない')
    hat=sorted((int(y),int(x),int(y2)-int(y)==6) for x,y,x2,y2 in re.findall(r'\\fill\[pattern=north east lines,pattern color=black!38\] \((\d+),(\d+)\) rectangle \((\d+),(\d+)\);',ov))
    if hat!=sorted(newb) or len(hat)!=14: err.append('図 9 の斜線が、新しく置いた 14 枚と違う')
    if '\\draw[red!80!black,line width=2pt] (22,36) rectangle (26,48);' not in ov or '列 $22$〜$25$、行 $36$〜$47$' not in para: err.append('図 9 の赤い枠が違う')
    nm={t:i+1 for i,t in enumerate(got)}; ns=lambda L:', '.join('$%d$'%nm[t] for t in sorted(L))
    for w in ('$\\B$ 型 $3$ 枚は '+ns([t for t in newb if not t[2] and t[1]==22])+' 番（一覧の','$\\A$ 型 $2$ 枚は '+ns([t for t in newb if t[2]])+' 番（','$\\B$ 型 $%d$ 枚は '%sum(1 for t in newb if t[1]==26)+ns([t for t in newb if t[1]==26])+' 番である',
              '行 $24$〜$35$）は、'+ns([(24,22,True),(30,22,True)])+' 番（','斜線をつけた $%d$ 枚'%len(newb),'新しく置いた $%d$ 枚'%len(newb)):
        if w not in para: err.append('付録 C に挙げた図 9 の番号が違う: '+w)
    print('図 9 の番号と項',len(lab),'斜線',len(hat))
    # 注意 8.2 (2 で割ったあとの長さ): 数字が、出力の一覧を半分にしたものと、PillarChoice.lean の定理から出ること
    k=tex.index('\\label{rem:pillar}'); rp=tex[k:tex.index('\\end{remark}',k)]
    half=[(r//2,cc//2,o) for r,cc,o in got]; nb=[(r//2,cc//2,o) for r,cc,o in newb]
    base=len(got)-len(nb)+2; colA=sorted([t[0] for t in half if t[2] and t[1]==11 and t not in nb]+[18,21])
    pairs=[r for r in colA if r+3 in colA]
    for w in ('$24\\times13$ の盤面の $%d$ 枚'%base,'新しく $%d$ 枚を置く'%len(nb),'$\\B$ 型 $%d$ 枚、新しい右端'%sum(1 for t in nb if not t[2] and t[1]==11),'$\\A$ 型 $%d$ 枚、柱より上'%sum(1 for t in nb if t[2]),
              '$\\B$ 型 $%d$ 枚である'%sum(1 for t in nb if t[1]==13),'$%d-2+%d=%d$'%(base,len(nb),len(got)),'$%d+%d=66$'%(base,len(nb)),'上端が行 $'+', '.join(map(str,colA))+'$ の $%d$ 枚'%len(colA),
              '上端が行 $'+', '.join(map(str,pairs))+'$ の四つ','$r=12$ と $r=18$ の二つ','置いた回数は $70$ になる'):
        if w not in rp: err.append('注意 8.2 の数字が違う: '+w)
    pc=open(L+'/BrickFaultFree/PillarChoice.lean',encoding='utf-8').read()
    if re.search(r'\b(sorry|axiom|native_decide)\b',re.sub(r'/-.*?-/','',pc,flags=re.S)): err.append('PillarChoice.lean に sorry などがある')
    thms=re.findall(r'^theorem (\S+)',pc,re.M)
    if any(recs.get(x)!={'propext','Classical.choice','Quot.sound'} for x in thms) or len(thms)!=6 or '六つの定理' not in tex: err.append('PillarChoice.lean の六つの定理の公理の記録か、定理の個数が違う')
    pcn=re.sub(r'\s+',' ',pc)
    for w in ('widen 2 3 6 3 13 (baseD 2 3 6 4 1) ≠ fig8','FaultFree 2 3 24 16 (widen 2 3 6 3 13 (baseD 2 3 6 4 1))','(baseD 2 3 6 4 1).card = 52','(widenNew 2 3 6 3 13).card = 14','(widenNew 2 3 9 0 13).card = 14',
              '= {9, 12, 15, 18}','= {12, 18}','(caseE 2 3 16 24).transpose.2 = 70','(caseE 2 3 16 24).transpose.1.card = 64','(caseD 2 3 24 16).2 = 66',
              'FaultFree 2 3 24 16 (caseE 2 3 16 24).transpose.1','{⟨0, 11, true⟩, ⟨9, 11, true⟩, ⟨12, 11, true⟩, ⟨15, 11, true⟩, ⟨18, 11, true⟩, ⟨21, 11, true⟩}'):
        if w not in pcn: err.append('PillarChoice.lean の文面が変わった: '+w)
    # pillar_bottom_new の 14 枚が、出力の一覧の「新しく置いた 14 枚」を半分にしたものであること
    pb=re.search(r'theorem pillar_bottom_new :\s*widenNew 2 3 9 0 13 =\s*\{(.*?)\}',pc,re.S).group(1)
    if sorted((int(r),int(cc),o=='true') for r,cc,o in re.findall(r'⟨(\d+), (\d+), (true|false)⟩',pb))!=sorted(nb): err.append('pillar_bottom_new の 14 枚が出力と違う')
# 9. 命題 6.4 の証明に書いた 6×8 の敷き詰めの 24 枚 (CaseTwo.lean の fig68)
f68=re.search(r'def fig68 : Finset Brick :=\s*\{(.*?)\}',src['CaseTwo'],re.S).group(1)
f68=sorted((int(r),int(cc),o=='true') for r,cc,o in re.findall(r'⟨(\d+), (\d+), (true|false)⟩',f68))
k=tex.index('\\input{figs/d68t.tex}\n\\end{center}\nこの敷き詰めで、'); seg=tex[k:tex.index('これも180度回しても変わらないので',k)]
ds=re.findall(r'\\\[\n(.*?)\n\\\]',seg,re.S); cells=[[tuple(map(int,x)) for x in re.findall(r'\((\d),(\d)\)',d)] for d in ds]
if len(cells)!=2 or sorted([(r,cc,True) for r,cc in cells[0]]+[(r,cc,False) for r,cc in cells[1]])!=f68 or '$%d$ 枚の $\\A$ 型の'%len(cells[0]) not in seg or '$%d$ 枚の $\\B$ 型の'%len(cells[1]) not in seg or '合わせて $%d$ 枚'%len(f68) not in tex[k:]: err.append('命題 6.4 の 24 枚が fig68 と違う')
d68=open(os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])),'figs','d68t.tex'),encoding='utf-8').read()   # 証明のそばに置いた図も同じ 24 枚か
if sorted((int(y),int(x),c=='A') for c,x,y in re.findall(r'fill=col([AB])\] \((\d+),(\d+)\) rectangle',d68))!=f68: err.append('命題 6.4 のそばの図が fig68 と違う')
print('6×8 の敷き詰め',len(f68),'枚')
# 10. しおり用に手で書いた例の番号 (付録 C の見出し) が、組版の記録 (.aux) の番号と同じか。.aux がなければ調べない
bm=re.search(r'\\texorpdfstring\{例\\ref\{ex:algo\}[^\n]*?\}\{例([\d.]+)の',tex); aux=os.path.splitext(sys.argv[1])[0]+'.aux'
if not bm: err.append('付録 C の見出しのしおり用の文字が見つからない')
elif os.path.exists(aux):
    nm=re.search(r'\\newlabel\{ex:algo\}\{\{([\d.]+)\}',open(aux,encoding='utf-8').read())
    if not nm or nm.group(1)!=bm.group(1): err.append('しおりの例の番号が本文と違う')
    else: print('しおりの例の番号',bm.group(1))
else: print('しおりの例の番号: 組版の記録 (.aux) がないので調べていない (組版のあとで走らせ直すこと)')
print('食い違い',len(err)); [print(' -',e) for e in err]
sys.exit(bool(err))
