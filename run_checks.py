#!/usr/bin/env python3
"""このパッケージの検査をまとめて走らせ、出力を記録 (*.log) と比べる。

使い方 (リポジトリの一番上で):
    python3 run_checks.py             Lean を使わない検査。4 コアで 2 分ほど。Python 3 だけで動く。
    python3 run_checks.py --lean      Lean の検査だけ (elan が要る)。二つのフォルダで lake build を済ませておく。
    python3 run_checks.py --write     記録を、今の出力で書き直す (上の二つのどちらにも付けられる)。
表示の各行は「一致」(match) か「食い違い」(mismatch) で始まる。最後の行が「食い違い 0」で、終了コードが 0 なら成功である。

Lean を使わない検査は、一時フォルダに写した上で走らせるので、もとのファイルは変わらない (--write のときの記録を除く)。
次のことを調べる。
  * 検査のプログラムが成功し (終了コード 0)、出力が記録と同じであること。
  * gen.py, fig8_overlay.py, en_check.py --write-figs で図を作り直すと、figs/ と figs_en/ のファイルと同じになること。
    図の番号、斜線、目盛り、色のついた線の書き誤りは、この比較で見つかる。
  * gen_tables.py の出力が Twsf030407/Tables.lean と同じであること。
  * わざと条件を誤らせた総当たりが、失敗として終わること (陰性対照)。論文の表の式か、Lean の定義の式を一つ書き換えると、
    lean_geom_check.py が食い違いを報告すること。引用したコードを一つ書き換えると、lean_check.py が食い違いを報告すること。
  * --lean のとき: 写しの上で、ライブラリに独自の公理と sorry を足すと AxiomCheck.lean が、定理に隠れた仮定を足すと
    StatementCheck.lean が、エラーで終わること (陰性対照。写しをビルドするので、数分かかる)。
  * 論文のフォルダの README.md の「調べた範囲」に書いた個数が、記録の数と同じであること。
    組版の記録 (.aux) があるときは、二つの README.md のページ数も比べる。
一つでも違えば、終了コード 1 で終わる。

English: runs all checks of this repository and compares their output with the committed logs.
Without options it needs only Python 3; with --lean it runs the Lean checks (after `lake build` in both Lean folders).
Each line of the output begins with 一致 (match) or 食い違い (mismatch); the run has succeeded if the last line
reads 食い違い 0 and the exit status is 0.
"""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile
sys.stdout.reconfigure(encoding='utf-8'); sys.stderr.reconfigure(encoding='utf-8')   # 表示は、端末の文字コードによらず UTF-8 にする

ROOT = os.path.dirname(os.path.abspath(__file__))
P, B, T = 'faultfree_tiling_paper', 'brick_faultfree_lean', 'twsf_030407_lean'
TEX = 'faultfree_tiling_paper.tex'
ENV = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1')

CROSS = ['1 2 12 12', '1 3 16 16', '2 3 20 20', '1 4 14 14', '3 4 22 22', '2 5 21 21', '1 1 4 4']
CONSTRUCT = ['2 3 60', '3 4 70', '2 5 70', '3 5 80', '1 3 40', '1 4 40', '1 5 45', '4 5 90', '2 7 90', '3 7 100']
# 記録のファイル: (フォルダ, [コマンド, ...])。コマンドが二つ以上のときは、出力をこの順につなぐ
JOBS = {
    P + '/gen.log': (P, ['gen.py']),
    P + '/noncoprime.log': (P, ['noncoprime_check.py ../%s/scripts' % B]),
    P + '/minimal.log': (P, ['minimal_check.py ' + x for x in ('1 2', '1 3', '1 4', '1 5', '2 3')]),
    P + '/lean_check.log': (P, ['lean_check.py %s ../%s' % (TEX, B)]),
    P + '/lean_geom_check.log': (P, ['lean_geom_check.py %s ../%s figs' % (TEX, B)]),
    P + '/dep_check.log': (P, ['dep_check.py %s figs ../%s' % (TEX, B)]),
    P + '/en_check.log': (P, ['en_check.py']),
    B + '/logs/crosscheck.log': (B, ['scripts/crosscheck.py ' + x for x in CROSS]),
    B + '/logs/construct.log': (B, ['scripts/construct.py ' + x for x in CONSTRUCT]),
    T + '/logs/vendor.log': (T, ['tools/check_vendor.py']),
    T + '/logs/construction.log': (T, ['tools/check_construction.py']),
}
LEAN = {
    B + '/logs/axioms.log': (B, ['lake env lean AxiomCheck.lean']),
    B + '/logs/statement_check.log': (B, ['lake env lean StatementCheck.lean']),
    B + '/logs/eval_example.log': (B, ['lake env lean EvalExample.lean']),
    B + '/logs/dep_graph.log': (B, ['lake env lean DepGraph.lean']),
    B + '/logs/leanchecker.log': (B, ['lake env leanchecker BrickFaultFree']),
    T + '/logs/axioms.log': (T, ['lake env lean AxiomCheck.lean']),
    T + '/logs/leanchecker.log': (T, ['lake env leanchecker Twsf030407 BrickFaultFree']),
    P + '/table6_check.log': (P, ['table6_check.py %s ../%s' % (TEX, B)]),
}
# 何も表示せずに終われば成功のもの: 記録には、コマンドと終了コードを書く
SILENT = ('statement_check.log', 'leanchecker.log')


def run(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r.returncode, r.stdout.decode('utf-8', 'replace').replace('\r\n', '\n')


def body(s):            # 記録のうち、# で始まる説明の行を除いたもの
    return '\n'.join(l.rstrip() for l in s.split('\n') if not l.startswith('#')).strip()


def copy(src, dst):     # フォルダを写す。もとが読み取り専用でも、写しは書き換えられるようにする
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns('.lake', '__pycache__'))
    for d, _, fs in os.walk(dst):
        for p in [d] + [os.path.join(d, f) for f in fs]:
            os.chmod(p, os.stat(p).st_mode | 0o200)


def label(s):           # lean_check.py の「しおり」の行は、組版の記録 (.aux) があるかどうかで変わるので比べない
    return '\n'.join(l for l in s.split('\n') if not l.startswith('しおりの例の番号'))


def job(name, cwd, cmds, silent=False):
    rc, out = 0, []
    for c in cmds:
        k, o = run(c.split() if c.startswith('lake') else [sys.executable] + c.split(), cwd)
        rc = rc or k
        head = '# %s\n' % c if len(cmds) > 1 else ''
        out.append(('$ %s\n終了コード %d\n' % (c, k) + o) if silent else head + o)
    return name, rc, ''.join(out)


USAGE = ('使い方 (usage): python3 run_checks.py [--lean] [--write]\n'
         '  (引数なし)  Lean を使わない検査 / the checks that do not need Lean\n'
         '  --lean      Lean の検査 (先に二つのフォルダで lake build) / the Lean checks, after lake build in both Lean folders\n'
         '  --write     記録を今の出力で書き直す / rewrite the logs with the present output\n'
         '成功 (success): 最後の行が「食い違い 0」(no mismatch) で、終了コードが 0')


def counts():
    """論文のフォルダの README.md の個数を記録と比べ、食い違いの一覧を返す。"""
    rd = lambda *p: open(os.path.join(ROOT, *p), encoding='utf-8').read()
    readme, res = rd(P, 'README.md'), []
    row = lambda key: [c.strip() for c in re.search(r'\| %s \|([^\n]*)\|' % re.escape(key), readme).group(1).split('|')]
    tab = {(ab.replace(' ', ''), l, n) for ab, l, n in zip(row('(a, b)'), row('L'), row('盤面の数'))}
    log = {('(%s,%s)' % (a, b), l, n) for a, b, l, n in
           re.findall(r'^(\d+) (\d+) boards up to (\d+) : all (\d+) valid boards', rd(B, 'logs', 'construct.log'), re.M)}
    if tab != log or len(log) != len(CONSTRUCT):
        res.append('construct.py の盤面の数の表: %s' % sorted(tab ^ log))
    g = re.search(r'組み立てた盤面: (\d+) 個.*?敷き詰めを出した盤面 (\d+) 個、存在しないと答えた盤面 (\d+) 個、置いた回数は最大で枚数の ([\d.]+) 倍', rd(P, 'gen.log'), re.S)
    nc = re.search(r'判定の定理との比較: (\d+) 盤面', rd(P, 'noncoprime.log'))
    mn = sum(int(x) for x in re.findall(r'以下の (\d+) 盤面', rd(P, 'minimal.log')))
    for what, pat in (('gen.py の 454 個', '組み立てた %s 個の盤面' % g.group(1)), ('gen.py の手順の個数', '%s 個の盤面で敷き詰めを出し、%s 個で' % g.group(2, 3)),
                      ('gen.py の倍率', 'この範囲での最大は %s 倍' % g.group(4)), ('noncoprime_check.py の個数', '合わせて %s 個の盤面' % nc.group(1)),
                      ('minimal_check.py の個数', '合わせて %d 個)' % mn)):
        if pat not in readme:
            res.append('%s: README.md に「%s」がない' % (what, pat))
    aux = os.path.join(ROOT, P, TEX[:-4] + '.aux')
    if os.path.exists(aux):
        m = re.search(r'@abspage@last\{(\d+)\}', open(aux, encoding='utf-8', errors='replace').read())
        for f, pat in ((rd('README.md'), '%s pages'), (rd('README.md'), '%sページ。1〜'), (readme, '(%s pages;'), (readme, '(%s ページ。')):
            if m and pat % m.group(1) not in f:
                res.append('ページ数: README.md に「%s」がない' % (pat % m.group(1)))
    return res


def lean_controls():
    """写しの上で、わざと誤らせたライブラリをビルドし、二つの検査がエラーで終わることを確かめる。食い違いの一覧を返す。"""
    res = []
    with tempfile.TemporaryDirectory() as tmp:
        w = os.path.join(tmp, B)
        copy(os.path.join(ROOT, B), w)
        os.makedirs(os.path.join(w, '.lake'))
        src = os.path.join(ROOT, B, '.lake')        # Mathlib はもとのフォルダのものを使い、このフォルダのビルドの結果は写す
        os.symlink(os.path.realpath(os.path.join(src, 'packages')), os.path.join(w, '.lake', 'packages'))
        shutil.copytree(os.path.join(src, 'build'), os.path.join(w, '.lake', 'build'))
        for f, old, new in (
                ('Related.lean', None, '\nnamespace BrickFaultFree\naxiom negControlAx : (0 : Nat) = 1\n'
                 'theorem negControlThm : (0 : Nat) = 1 := negControlAx\ntheorem negControlSorry : (0 : Nat) = 1 := sorry\nend BrickFaultFree\n'),
                ('Minimal.lean', 'theorem minimal_board_iff (ha : 0 < a)', 'theorem minimal_board_iff [Fact False] (ha : 0 < a)')):
            p = os.path.join(w, 'BrickFaultFree', f)
            s = open(p, encoding='utf-8').read()
            if old is not None and s.count(old) != 1:
                return ['陰性対照: %s に、書き換える文面がない' % f]
            open(p, 'w', encoding='utf-8').write(s + new if old is None else s.replace(old, new))
        k, o = run(['lake', 'build', 'BrickFaultFree'], w)
        if k:
            return ['陰性対照: 書き換えたライブラリのビルドが失敗した: ' + o.strip().split('\n')[-1]]
        k, o = run(['lake', 'env', 'lean', 'AxiomCheck.lean'], w)
        if not (k and '標準以外の公理に依存する宣言' in o and 'negControlThm' in o and 'negControlSorry' in o and 'sorryAx' in o):
            res.append('陰性対照: AxiomCheck.lean が、足した公理と sorry を見つけない')
        k, o = run(['lake', 'env', 'lean', 'StatementCheck.lean'], w)
        if not (k and 'error' in o):
            res.append('陰性対照: StatementCheck.lean が、隠れた仮定を見つけない')
    return res


def main():
    args = sys.argv[1:]
    if set(args) & {'-h', '--help'}:
        print(USAGE)
        sys.exit(0)
    if set(args) - {'--lean', '--write'}:
        sys.exit(USAGE)
    lean, write = '--lean' in args, '--write' in args
    bad = []

    def say(ok, what):
        print(('一致    ' if ok else '食い違い ') + what, flush=True)
        if not ok:
            bad.append(what)

    def finish(name, rc, out, cmds=()):
        p = os.path.join(ROOT, name)
        old = open(p, encoding='utf-8').read() if os.path.exists(p) else ''
        same = label(body(old)) == label(body(out))
        if rc == 0 and write and not same:
            head = []           # 記録の初めにある説明の行 (次の空行か出力まで) は残す。コマンドの行 (# コマンド) は出力の側にあるので、残す行に数えない
            for l in old.split('\n'):
                if not l.startswith('#') or l in ['# ' + c for c in cmds]:
                    break
                head.append(l + '\n')
            open(p, 'w', encoding='utf-8').write(''.join(head) + ('\n' if head else '') + out)
            print('書き直した', name)
            return
        say(rc == 0 and same, name + ('' if rc == 0 else ' (終了コード %d)' % rc))
        if rc:
            print('\n'.join('    ' + l for l in out.strip().split('\n')[-5:]))

    if lean:
        if not shutil.which('lake'):
            sys.exit('lake が見つからない。elan で Lean を入れ、二つの Lean のフォルダで lake build を済ませてから走らせる。')
        for f in (B, T):
            rc, out = run(['lake', 'build'], os.path.join(ROOT, f))
            last = out.strip().split('\n')[-1]
            logged = open(os.path.join(ROOT, f, 'logs', 'build.log'), encoding='utf-8').read().strip().split('\n')[-1]
            say(rc == 0 and last == logged, f + ' の lake build: ' + last)
        for name, (d, cmds) in LEAN.items():
            finish(*job(name, os.path.join(ROOT, d), cmds, name.endswith(SILENT)), cmds)
        r = lean_controls()
        say(not r, '陰性対照 (足した公理と sorry、隠れた仮定を、検査が見つけること)')
        for x in r:
            print('    ' + x)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            for d in (P, B, T):
                copy(os.path.join(ROOT, d), os.path.join(tmp, d))
            fig = os.path.join(tmp, 'fig')      # 図は、別の写しの上で作り直す
            shutil.copytree(os.path.join(tmp, P), os.path.join(fig, P))
            shutil.copytree(os.path.join(tmp, B, 'logs'), os.path.join(fig, B, 'logs'))
            shutil.copytree(os.path.join(tmp, B, 'scripts'), os.path.join(fig, B, 'scripts'))

            def figures():
                w = os.path.join(fig, P)
                for x in ('figs', 'figs_en'):
                    for f in os.listdir(os.path.join(w, x)):
                        if f != 'dep.tex' or x == 'figs_en':
                            os.remove(os.path.join(w, x, f))
                res = []
                for c in ('gen.py', 'fig8_overlay.py ../%s/logs/eval_example.log figs/ex5.tex' % B, 'en_check.py --write-figs'):
                    k, o = run([sys.executable] + c.split(), w)
                    if k:
                        res.append((c, o))
                for x in ('figs', 'figs_en'):
                    a, b = os.path.join(ROOT, P, x), os.path.join(w, x)
                    for f in sorted(set(os.listdir(a)) | set(os.listdir(b))):
                        q = [open(os.path.join(z, f), encoding='utf-8').read() if os.path.exists(os.path.join(z, f)) else None for z in (a, b)]
                        if q[0] != q[1]:
                            res.append((x + '/' + f, '作り直したものと違う'))
                return res

            def tables():
                k, o = run([sys.executable, 'tools/gen_tables.py', 'tools/tilings.json'], os.path.join(tmp, T))
                return k == 0 and o == open(os.path.join(ROOT, T, 'Twsf030407', 'Tables.lean'), encoding='utf-8').read().replace('\r\n', '\n')

            def control():      # 条件 2 を「1 組以上」に弱めると、crosscheck.py が失敗すること
                w = os.path.join(tmp, 'control')
                os.makedirs(w)
                s = open(os.path.join(ROOT, B, 'scripts', 'crosscheck.py'), encoding='utf-8').read()
                t = s.replace('nreps_pos(a, b, p) >= 2 and nreps_pos(a, b, q) >= 2', 'nreps_pos(a, b, p) >= 1 and nreps_pos(a, b, q) >= 1')
                open(os.path.join(w, 'c.py'), 'w', encoding='utf-8').write(t)
                return t != s and run([sys.executable, 'c.py', '2', '3', '14', '14'], w)[0] == 1

            def control2():     # 論文、図、Lean のどれか一つだけを書き換えると、照合が食い違いを報告すること
                res = []
                for i, (f, old, new, c) in enumerate((
                        (P + '/' + TEX, '\\ro{0}{c}', '\\ro{1}{c}', 'lean_geom_check.py %s ../%s figs' % (TEX, B)),
                        (P + '/figs/d65.tex', '(0,0) rectangle (1,2);', '(0,0) rectangle (2,1);', 'lean_geom_check.py %s ../%s figs' % (TEX, B)),
                        (B + '/BrickFaultFree/Defs.lean', 'Finset.range m ×ˢ Finset.range n', 'Finset.range n ×ˢ Finset.range m', 'lean_check.py %s ../%s' % (TEX, B)))):
                    w = os.path.join(tmp, 'control%d' % i)
                    for d in (P, B, T):
                        shutil.copytree(os.path.join(tmp, d), os.path.join(w, d))
                    s = open(os.path.join(w, f), encoding='utf-8').read()
                    if old not in s:
                        res.append('%s に、書き換える文面がない' % f)
                        continue
                    open(os.path.join(w, f), 'w', encoding='utf-8').write(s.replace(old, new, 1))
                    k, o = run([sys.executable] + c.split(), os.path.join(w, P))
                    if k != 1 or 'Traceback' in o or not re.search(r'食い違い [1-9]', o):
                        res.append('%s を書き換えても、%s が食い違いを報告しない' % (f, c.split()[0]))
                return res

            with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 2) as ex:
                # gen.py は図を書き出すので、記録との比較は、もとの図を調べるほかの検査とは別の写しで行う
                fs = {ex.submit(job, n, os.path.join(tmp, d), c): n for n, (d, c) in JOBS.items() if not n.endswith('/gen.log')}
                c2 = control2()     # 写しをさらに写した上で行うので、並行して走るほかの検査には響かない
                ff, ft, fc = ex.submit(figures), ex.submit(tables), ex.submit(control)
                for f in concurrent.futures.as_completed(fs):
                    finish(*f.result(), JOBS[fs[f]][1])
                r = ff.result()
                say(not r, '図を作り直したもの (figs/, figs_en/)')
                for x, o in r:
                    print('    ' + x + ': ' + o.strip().split('\n')[-1])
                say(ft.result(), T + '/Twsf030407/Tables.lean を書き出し直したもの')
                say(fc.result(), '陰性対照 (条件を弱めた総当たりが失敗すること)')
                say(not c2, '陰性対照 (論文、図、Lean の片方だけを書き換えると、照合が食い違いを報告すること)')
                for x in c2:
                    print('    ' + x)
            d, c = JOBS[P + '/gen.log']
            finish(*job(P + '/gen.log', os.path.join(fig, d), c), c)
        r = counts()
        say(not r, 'README.md の個数と記録')
        for x in r:
            print('    ' + x)
        print('Lean の検査 %d 件は走らせていない (--lean で走らせる) / not run: the %d Lean checks (use --lean)' % (len(LEAN) + 3, len(LEAN) + 3))
    print('食い違い', len(bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
