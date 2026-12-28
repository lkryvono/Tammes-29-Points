import Tammes.DegSat
import Tammes.GeoClique3
import N29.T32
import N29.Base

/-! # 29 points: no vertex of degree at least 10, bounds for the angles of a tile

Written by work/face/cas29/gen29.py from the integers of worker X4 (cert/work/x4/n29/final/more29.json). -/

namespace N29
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a vertex of degree at least 10 -/
def high : TagData := .of [-256, -170, -166, -177] [-17180224, -12433388, -12150090, -12952227] [[0, 23], [0, 5, 2, 8], [0, 0, 0, 6], [0, 0, 0, 12]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geoRows : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -109790), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -36587),
  ((-1000, 0, 0, 242), (-1000, 0, 0, 0), (0, 0, 0, 0), -2623108)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
/-- one evaluation of the packed check proves the tile bounds of a list of rows -/
theorem rows_hold {L : List Row} (h : rowsOK (tbOf 33 T32.rows) L = true) : ∀ r ∈ L, Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) h
theorem holds : ∀ r ∈ high.rows1 ++ geoRows, Holds c0 r := rows_hold (by decide +kernel)

variable {T : Atlas 29} {Y : Fin 29 → V} {R g : Fin 29 → Fin 29 → ℝ}

theorem lt_high (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 29) : (T.nbr v).card < 10 :=
  lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (lam := 12433388) (mU := 4598598) (m := 4829208) (k0 := 10) (by decide +kernel) H s v

theorem geo_ok : ∀ r ∈ geoRows, Holds c0 r := fun r h => holds r (List.mem_append_right _ h)

theorem cliqueTiles : CliqueTiles c0 (((36587 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((242 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((-2623108 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  have h := geo_ok
  simp only [geoRows, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2
theorem cliqueNum : CliqueNumP c0 (((36587 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) := by constructor <;> norm_num [c0]

end N29
