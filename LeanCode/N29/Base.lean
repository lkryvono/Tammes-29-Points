import Tammes.MainHull
import Tammes.RefCase
import N29.Statement

/-! # 29 points: the constants that all parts use

The number `c0`, the triangulation of the hull of the reference (positively oriented, in the numbering of the table) and its edges. Written by
work/a/n29/mkref29.py from the table of N29/Statement.lean. The point number 9 is free. -/

namespace N29
open Tammes

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 780282 / 1000000

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num
theorem c_le_c0 {c : ℝ} (h : c ≤ 780281415948817 / 10 ^ 15) : c ≤ c0 := h.trans (by unfold c0; norm_num)

/-- the 54 triangles of the hull of the reference -/
def faces : List (Triple 29) := [(0, 6, 15), (0, 8, 14), (0, 14, 28), (0, 15, 8), (0, 27, 6), (0, 28, 27), (1, 2, 27), (1, 7, 9), (1, 9, 2), (1, 10, 7),
  (1, 19, 10), (1, 27, 19), (2, 6, 27), (2, 9, 17), (2, 17, 25), (2, 25, 6), (3, 7, 21), (3, 9, 7), (3, 11, 13), (3, 13, 17),
  (3, 17, 9), (3, 21, 11), (4, 11, 22), (4, 13, 11), (4, 22, 23), (4, 23, 25), (4, 25, 13), (5, 8, 23), (5, 14, 8), (5, 16, 14),
  (5, 22, 26), (5, 23, 22), (5, 26, 16), (6, 25, 15), (7, 10, 20), (7, 20, 21), (8, 15, 23), (10, 12, 24), (10, 19, 12), (10, 24, 20),
  (11, 18, 22), (11, 21, 18), (12, 14, 16), (12, 16, 24), (12, 19, 28), (12, 28, 14), (13, 25, 17), (15, 25, 23), (16, 26, 24), (18, 20, 26),
  (18, 21, 20), (18, 26, 22), (19, 27, 28), (20, 24, 26)]

/-- the 76 edges of the hull between points of the core (5 more edges contain the free point) -/
def edges : List (Fin 29 × Fin 29) := [(0, 6), (0, 8), (0, 14), (0, 15), (0, 27), (0, 28), (1, 2), (1, 7), (1, 10), (1, 19), (1, 27), (2, 6), (2, 17), (2, 25), (2, 27), (3, 7), (3, 11), (3, 13),
  (3, 17), (3, 21), (4, 11), (4, 13), (4, 22), (4, 23), (4, 25), (5, 8), (5, 14), (5, 16), (5, 22), (5, 23), (5, 26), (6, 15), (6, 25), (6, 27), (7, 10), (7, 20),
  (7, 21), (8, 14), (8, 15), (8, 23), (10, 12), (10, 19), (10, 20), (10, 24), (11, 13), (11, 18), (11, 21), (11, 22), (12, 14), (12, 16), (12, 19), (12, 24), (12, 28), (13, 17),
  (13, 25), (14, 16), (14, 28), (15, 23), (15, 25), (16, 24), (16, 26), (17, 25), (18, 20), (18, 21), (18, 22), (18, 26), (19, 27), (19, 28), (20, 21), (20, 24), (20, 26), (22, 23),
  (22, 26), (23, 25), (24, 26), (27, 28)]

/-- the inner products of the rounded table -/
noncomputable def prod (i j : Fin 29) : ℝ := (RefK.tp table i j : ℝ) / 10 ^ 24

end N29
