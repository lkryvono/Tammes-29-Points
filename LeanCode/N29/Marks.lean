import Tammes.DegCls
import N29.More

/-! # 29 points: not two vertices of degree 9

Weights and prices by worker X4 (cert/work/x4/n29/final/marks32.json); written by work/face/cas29/gen29.py. Labels: degree at most 5 | higher | marked. -/

namespace N29
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000
variable {T : Atlas 29} {Y : Fin 29 → V} {R g : Fin 29 → Fin 29 → ℝ}

def m99 : TagData := .of [-45, -48, -64, -64] [-3293698, -3513979, -4332548, -4332548] [[0, 0, 2, 2], [0, 0, 7, 7], [0, 0, 1, 1], [0, 0, 0, 1]] [[0, 1, 2, 2], [0, 3, 0, 0], [0, 0, 8, 8], [0, 0, 0, 8]] 0 0
theorem m99_rows : ∀ r ∈ m99.rowsL true, Holds c0 r := rows_hold (by decide +kernel)
theorem m99_num : m99.NumL (3380062) (1318679) 4 9 := by decide +kernel

theorem no99 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) {a b : Fin 29} (ha : (T.nbr a).card = 9) (hb : (T.nbr b).card = 9) : a = b :=
  TagData.no_two m99 (TagData.of_sym ..) c0_lt_one m99_rows m99_num (by decide +kernel) H s deg ha hb

end N29
