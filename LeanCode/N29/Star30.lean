import N29.Star30.Rows
import N29.StarJ.OppH
import N29.Opp
import Tammes.StarPrice4
import N29.Star30.Pm
import N29.Star30.C00
import N29.Star30.C01
import N29.Star30.C02
import N29.Star30.C03
import N29.Star30.C04
import N29.Star30.C10
import N29.Star30.C11
import N29.Star30.C12
import N29.Star30.C13
import N29.Star30.C20
import N29.Star30.C21
import N29.Star30.C22
import N29.Star30.C23
import N29.Star30.C31
import N29.Star30.C32
import N29.Star30.C33
import N29.Star30.C42
import N29.Star30.C43
import N29.Star30.C54
import N29.Star30.C55
import N29.Star30.C66

/-! # The prices of the stars for 30 points at the constant of 29 points (worker C, written by work/C/none30/star30.py, a copy of B's star26.py; data of X4, X1)

Used for the statement that no admissible configuration of 30 points exists at `N29.c0`. The bounds of the stars are those of 29 points (`N29.StarJ.VF`, `VG` with `okSF` and so on): they do not speak of the number of points.
For each of the 6 classes of numbers of degrees that are searched, `N29.Star30.C<i>.s1`, `s2`, `s3`: the three tables `X1`, `X2`, `X3` of N29/Star30/T<i>.lean are prices of stars (`StarsP`) for every hull of 30 points.
`none`: the prices exclude the other 121 classes. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace N29
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK Tammes.Star Tammes.StarK

namespace Star30
theorem geo (Y : Fin 30 → V) (T : Atlas 30) (R g : Fin 30 → Fin 30 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

/-- the budget of the first cost for 30 points, the number of X4's full30.json -/
theorem budF (n0 n1 : Nat) : Tammes.StarK.bud F 30 n0 n1 5431407274 = true := by
  have h : Tammes.StarK.bud F 30 0 0 5431407274 = true := by decide +kernel
  rw [← h]; unfold Tammes.StarK.bud F; simp only [Nat.mul_eq, Nat.zero_mul]

/-- the prices of the tiles for 4 colours and opposite colours (`N29.Opp.tiles`), for 30 points -/
theorem opp {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ} (H : IsHull T (780282 / 1000000) Y R g) (s : Sep (780282 / 1000000) Y) : Prices4 T Opp.V (gM4 Opp.Q) :=
  prices4_of H s (by norm_num) Opp.tiles fun d h4 h7 => by interval_cases d <;> decide +kernel
/-- the prices of the tiles that depend on the three degrees only (`N29.StarJ.OppH.tiles`), for 30 points -/
theorem oppH {T : Atlas 30} {Y : Fin 30 → V} {R g : Fin 30 → Fin 30 → ℝ} (H : IsHull T (780282 / 1000000) Y R g) (s : Sep (780282 / 1000000) Y) : Prices4 T OppH.V (gM4 OppH.Q) :=
  prices4_of H s (by norm_num) OppH.tiles fun d h4 h7 => by interval_cases d <;> decide +kernel

theorem prices2 (T : Atlas 30) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = Q2 := by decide +kernel
  rw [← e]; exact opp H s
def W3 (d : ℕ) : ℤ := 3 * OppH.V d
theorem prices3 (T : Atlas 30) (G : Tammes.Star.Geo c0 T) : Prices4 T W3 (gM4 Q3) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  exact scale4 3 (oppH H s) (fun i _ => by unfold W3; norm_num) (by decide +kernel)

theorem C00.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C00.X1 [0, 12, 18, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C00.fin C00.words
theorem C00.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C00.X2 [0, 12, 18, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C00.sy2 C00.fc2 C00.sc2 (by decide +kernel)
theorem C00.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C00.X3 [0, 12, 18, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C00.sy3 C00.fc3 C00.sc3 (by decide +kernel)
theorem C01.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C01.X1 [0, 13, 16, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C01.fin C01.words
theorem C01.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C01.X2 [0, 13, 16, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C01.sy2 C01.fc2 C01.sc2 (by decide +kernel)
theorem C01.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C01.X3 [0, 13, 16, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C01.sy3 C01.fc3 C01.sc3 (by decide +kernel)
theorem C02.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C02.X1 [0, 14, 14, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C02.fin C02.words
theorem C02.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C02.X2 [0, 14, 14, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C02.sy2 C02.fc2 C02.sc2 (by decide +kernel)
theorem C02.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C02.X3 [0, 14, 14, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C02.sy3 C02.fc3 C02.sc3 (by decide +kernel)
theorem C10.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C10.X1 [1, 10, 19, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C10.fin C10.words
theorem C10.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C10.X2 [1, 10, 19, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C10.sy2 C10.fc2 C10.sc2 (by decide +kernel)
theorem C10.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C10.X3 [1, 10, 19, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C10.sy3 C10.fc3 C10.sc3 (by decide +kernel)
theorem C11.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C11.X1 [1, 11, 17, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C11.fin C11.words
theorem C11.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C11.X2 [1, 11, 17, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C11.sy2 C11.fc2 C11.sc2 (by decide +kernel)
theorem C11.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C11.X3 [1, 11, 17, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C11.sy3 C11.fc3 C11.sc3 (by decide +kernel)
theorem C12.s1 : StarsP (Tammes.Star.Geo (nv := 30) c0) C12.X1 [1, 12, 15, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C12.fin C12.words
theorem C12.s2 : StarsP (Tammes.Star.Geo (nv := 30) c0) C12.X2 [1, 12, 15, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C12.sy2 C12.fc2 C12.sc2 (by decide +kernel)
theorem C12.s3 : StarsP (Tammes.Star.Geo (nv := 30) c0) C12.X3 [1, 12, 15, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C12.sy3 C12.fc3 C12.sc3 (by decide +kernel)

/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 18, 0], [0, 13, 16, 1], [0, 14, 14, 2], [1, 10, 19, 0], [1, 11, 17, 1], [1, 12, 15, 2]]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[0, 15, 12, 3], [0, 16, 10, 4], [0, 17, 8, 5], [0, 18, 6, 6], [0, 19, 4, 7], [0, 20, 2, 8], [0, 21, 0, 9], [1, 13, 13, 3], [1, 14, 11, 4], [1, 15, 9, 5], [1, 16, 7, 6], [1, 17, 5, 7], [1, 18, 3, 8], [1, 19, 1, 9], [2, 8, 20, 0], [2, 9, 18, 1], [2, 10, 16, 2], [2, 11, 14, 3], [2, 12, 12, 4], [2, 13, 10, 5], [2, 14, 8, 6], [2, 15, 6, 7], [2, 16, 4, 8], [2, 17, 2, 9], [2, 18, 0, 10], [3, 6, 21, 0], [3, 7, 19, 1], [3, 8, 17, 2], [3, 9, 15, 3], [3, 10, 13, 4], [3, 11, 11, 5], [3, 12, 9, 6], [3, 13, 7, 7], [3, 14, 5, 8], [3, 15, 3, 9], [3, 16, 1, 10], [4, 4, 22, 0], [4, 5, 20, 1], [4, 6, 18, 2], [4, 7, 16, 3], [4, 8, 14, 4], [4, 9, 12, 5], [4, 10, 10, 6], [4, 11, 8, 7], [4, 12, 6, 8], [4, 13, 4, 9], [4, 14, 2, 10], [4, 15, 0, 11], [5, 2, 23, 0], [5, 3, 21, 1], [5, 4, 19, 2], [5, 5, 17, 3], [5, 6, 15, 4], [5, 7, 13, 5], [5, 8, 11, 6], [5, 9, 9, 7], [5, 10, 7, 8], [5, 11, 5, 9], [5, 12, 3, 10], [5, 13, 1, 11], [6, 0, 24, 0], [6, 1, 22, 1], [6, 2, 20, 2], [6, 3, 18, 3], [6, 4, 16, 4], [6, 5, 14, 5], [6, 6, 12, 6], [6, 7, 10, 7], [6, 8, 8, 8], [6, 9, 6, 9], [6, 10, 4, 10], [6, 11, 2, 11], [6, 12, 0, 12], [7, 0, 21, 2], [7, 1, 19, 3], [7, 2, 17, 4], [7, 3, 15, 5], [7, 4, 13, 6], [7, 5, 11, 7], [7, 6, 9, 8], [7, 7, 7, 9], [7, 8, 5, 10], [7, 9, 3, 11], [7, 10, 1, 12], [8, 0, 18, 4], [8, 1, 16, 5], [8, 2, 14, 6], [8, 3, 12, 7], [8, 4, 10, 8], [8, 5, 8, 9], [8, 6, 6, 10], [8, 7, 4, 11], [8, 8, 2, 12], [8, 9, 0, 13], [9, 0, 15, 6], [9, 1, 13, 7], [9, 2, 11, 8], [9, 3, 9, 9], [9, 4, 7, 10], [9, 5, 5, 11], [9, 6, 3, 12], [9, 7, 1, 13], [10, 0, 12, 8], [10, 1, 10, 9], [10, 2, 8, 10], [10, 3, 6, 11], [10, 4, 4, 12], [10, 5, 2, 13], [10, 6, 0, 14], [11, 0, 9, 10], [11, 1, 7, 11], [11, 2, 5, 12], [11, 3, 3, 13], [11, 4, 1, 14], [12, 0, 6, 12], [12, 1, 4, 13], [12, 2, 2, 14], [12, 3, 0, 15], [13, 0, 3, 14], [13, 1, 1, 15], [14, 0, 0, 16]]

theorem classes_all : ∀ a b c d, a + b + c + d = 30 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 14 := by omega
  have hd : d ≤ 16 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 30 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide
end Star30

/-- the prices of the stars exclude the other classes -/
theorem Star30.none : ∀ N ∈ Star30.rest, ∀ T : Atlas 30, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [Star30.rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C03.fin rfl Star30.C03.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C04.fin rfl Star30.C04.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 97326543) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C13.fin rfl Star30.C13.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 209416640) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C20.fin rfl Star30.C20.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C21.fin rfl Star30.C21.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C22.fin rfl Star30.C22.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C23.fin rfl Star30.C23.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 40786337) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C31.fin rfl Star30.C31.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C32.fin rfl Star30.C32.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C33.fin rfl Star30.C33.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 152876434) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C42.fin rfl Star30.C42.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C43.fin rfl Star30.C43.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 264966531) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C54.fin rfl Star30.C54.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C55.fin rfl Star30.C55.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 96336228) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star30.rowsF Star30.rowsG (by norm_num) Star30.C66.fin rfl Star30.C66.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 208426325) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsF (B := 5431407274) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 39796022) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star30.rowsG (B := 0) (by decide +kernel) reg n G

end N29
end
