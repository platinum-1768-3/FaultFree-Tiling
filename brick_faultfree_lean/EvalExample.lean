import BrickFaultFree

/-!
# 例 8.1 の出力 (論文の付録 C に載せたもの)

`build 4 6 48 32` を Lean に計算させて、返った値を表示する。ライブラリには含めていない。実行は

    lake env lean EvalExample.lean

出力の記録は `logs/eval_example.log`。

`build` の値は、敷き詰め (ブロックの有限集合) と回数の組である。有限集合には並び順がないので、
下の `listing` で、盤面の行と列の順に並べた一覧にしてから表示する。`listing` は表示のためだけの関数で、
証明には使っていない。一覧がブロックをもらさず挙げていることは、二つ目の `#eval` (集合の枚数と
一覧の長さ) と、三つ目の `#eval` (図 8 の配置 `fig8` を 2 倍に拡大したものと等しいこと) で確かめる。
三つ目と同じことは、定理 `build_four_six_48_32` として証明してある。
-/

open BrickFaultFree

-- 長い一覧が途中で `⋯` に省略されないようにする (表示だけの設定)。
set_option pp.maxSteps 1000000
set_option pp.deepTerms true

/-- `m × n` の盤面の行と列の順に、`T` のブロックを `(row, col, rot)` の一覧にする。 -/
def listing (m n : ℕ) (T : Finset Brick) : List (ℕ × ℕ × Bool) :=
  (List.range m).flatMap fun r => (List.range n).flatMap fun c =>
    [false, true].filterMap fun o => if (⟨r, c, o⟩ : Brick) ∈ T then some (r, c, o) else none

#eval (build 4 6 48 32).map fun S => (listing 48 32 S.1, S.2)

#eval (build 4 6 48 32).map fun S => (S.1.card, (listing 48 32 S.1).length)

#eval (build 4 6 48 32).map fun S => decide (S.1 = scaleT 2 fig8)
