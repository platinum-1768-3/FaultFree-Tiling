import Twsf030407.Construction

/-!
# 図と表の配置どうしの比較

* 表三〜表六の敷き詰めのうち、`Construction.lean` の族 `figG1`, `figG2` に値を入れたもの (またはその転置) と
  一致するもの。表六の 27 個は、すべてそうである。表の配置は原本の画像から読み取ったものなので、
  読み取りと、図三十八・図四十の一般の配置とが食い違っていないことの確認にもなる。
* 作品の図三十八・図四十の配置と、`BrickFaultFree` の基本形 D, E、Robinson の論文の図 1 との比較
  (`2×3` のブロック)。どれとも、回転や裏返しを含めて一致しない。
-/

namespace Twsf

open BrickFaultFree

/-- 縦 `m` の盤面の中で、ブロックを上下に裏返す。 -/
def flipV (a b m : ℕ) (β : Brick) : Brick := ⟨m - (β.row + β.height a b), β.col, β.rot⟩

/-- 横 `n` の盤面の中で、ブロックを左右に裏返す。 -/
def flipH (a b n : ℕ) (β : Brick) : Brick := ⟨β.row, n - (β.col + β.width a b), β.rot⟩

/-! ## 表の敷き詰めと、図の配置の族 -/

/-- 表六の `m = 11, 13, 17` の行 (12 個) は、図三十八の配置を横へ `k` 回、縦へ `B` を `s` 段広げたもの。 -/
theorem table6_eq_figG1 :
    figG1 2 3 6 0 0 0 = t6_11x18.toFinset ∧ figG1 2 3 6 1 0 0 = t6_11x24.toFinset ∧
    figG1 2 3 6 2 0 0 = t6_11x30.toFinset ∧ figG1 2 3 6 3 0 0 = t6_11x36.toFinset ∧
    figG1 2 3 6 0 1 0 = t6_13x18.toFinset ∧ figG1 2 3 6 1 1 0 = t6_13x24.toFinset ∧
    figG1 2 3 6 2 1 0 = t6_13x30.toFinset ∧ figG1 2 3 6 3 1 0 = t6_13x36.toFinset ∧
    figG1 2 3 6 0 3 0 = t6_17x18.toFinset ∧ figG1 2 3 6 1 3 0 = t6_17x24.toFinset ∧
    figG1 2 3 6 2 3 0 = t6_17x30.toFinset ∧ figG1 2 3 6 3 3 0 = t6_17x36.toFinset := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 表六の `m = 14, 16` の行 (10 個) は、図四十の配置を縦へ `s` 段、横へ `t` 列広げたもの。 -/
theorem table6_eq_figG2 :
    figG2 2 3 6 0 0 = t6_14x15.toFinset ∧ figG2 2 3 6 0 1 = t6_14x18.toFinset ∧
    figG2 2 3 6 0 2 = t6_14x21.toFinset ∧ figG2 2 3 6 0 3 = t6_14x24.toFinset ∧
    figG2 2 3 6 0 4 = t6_14x27.toFinset ∧ figG2 2 3 6 1 0 = t6_16x15.toFinset ∧
    figG2 2 3 6 1 1 = t6_16x18.toFinset ∧ figG2 2 3 6 1 2 = t6_16x21.toFinset ∧
    figG2 2 3 6 1 3 = t6_16x24.toFinset ∧ figG2 2 3 6 1 4 = t6_16x27.toFinset := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 表六の `m = 15` の行 (5 個) は、図四十の配置を縦へ `s` 段広げたものを、上下に裏返して転置したもの。 -/
theorem table6_eq_figG2_transpose :
    transposeT ((figG2 2 3 6 0 0).image (flipV 2 3 14)) = t6_15x14.toFinset ∧
    transposeT ((figG2 2 3 6 1 0).image (flipV 2 3 16)) = t6_15x16.toFinset ∧
    transposeT ((figG2 2 3 6 2 0).image (flipV 2 3 18)) = t6_15x18.toFinset ∧
    transposeT ((figG2 2 3 6 3 0).image (flipV 2 3 20)) = t6_15x20.toFinset ∧
    transposeT ((figG2 2 3 6 4 0).image (flipV 2 3 22)) = t6_15x22.toFinset := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- 表三の `5×6`、表四の `m = 7` の行、表五の `m = 9` の行は、図二十三の配置 (`figG1` で `a = 1`) を
横へ `k` 回広げたもの。 -/
theorem table345_eq_figG1 :
    figG1 1 2 2 0 0 0 = t3_5x6.toFinset ∧
    figG1 1 3 3 0 0 0 = t4_7x9.toFinset ∧ figG1 1 3 3 1 0 0 = t4_7x12.toFinset ∧
    figG1 1 3 3 2 0 0 = t4_7x15.toFinset ∧ figG1 1 3 3 3 0 0 = t4_7x18.toFinset ∧
    figG1 1 4 4 0 0 0 = t5_9x12.toFinset ∧ figG1 1 4 4 1 0 0 = t5_9x16.toFinset ∧
    figG1 1 4 4 2 0 0 = t5_9x20.toFinset ∧ figG1 1 4 4 3 0 0 = t5_9x24.toFinset := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 基本形 D, E、Robinson の図 1 との比較 (`2×3` のブロック) -/

/-- 図三十八の配置 (`2×3` のブロック、`11×18`、33 枚) を、そのまま・上下に裏返す・左右に裏返す・180 度回す、
の四通りに置いたとき、基本形 D (同じ大きさ、転置したもの) と同じ位置にあるブロックの枚数は、順に
`0, 5, 8, 3`。どの置き方でも一致しない。 -/
theorem fig38_vs_baseD :
    [id, flipV 2 3 11, flipH 2 3 18, flipV 2 3 11 ∘ flipH 2 3 18].map
      (fun σ => (((figG1 2 3 6 0 0 0).image σ) ∩ transposeT (baseD 2 3 6 3 0)).card) = [0, 5, 8, 3] ∧
    (figG1 2 3 6 0 0 0).card = 33 := by
  constructor <;> decide +kernel

/-- 同じ四通りの置き方で、Robinson の論文の図 1 (`BrickFaultFree` の `robinsonFig1`) と同じ位置にある
ブロックの枚数は、順に `3, 14, 7, 2`。 -/
theorem fig38_vs_robinson :
    [id, flipV 2 3 11, flipH 2 3 18, flipV 2 3 11 ∘ flipH 2 3 18].map
      (fun σ => (((figG1 2 3 6 0 0 0).image σ) ∩ robinsonFig1).card) = [3, 14, 7, 2] := by
  decide +kernel

/-- 図四十の配置 (`2×3` のブロック、`14×15`、35 枚) を四通りに置いたとき、基本形 E (同じ大きさ) と同じ位置に
あるブロックの枚数は、順に `2, 6, 6, 2`。 -/
theorem fig40_vs_baseE :
    [id, flipV 2 3 14, flipH 2 3 15, flipV 2 3 14 ∘ flipH 2 3 15].map
      (fun σ => (((figG2 2 3 6 0 0).image σ) ∩ baseE 2 3 6 0).card) = [2, 6, 6, 2] ∧
    (figG2 2 3 6 0 0).card = 35 := by
  constructor <;> decide +kernel

end Twsf
