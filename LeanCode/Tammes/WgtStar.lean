import Tammes.WgtBox

/-! # The weighted star of a word is the weighted star `Fw` (worker B) -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
variable {nv : ℕ} {T : Atlas nv} {p : Fin nv → Fin nv → ℝ} {I : Fin nv → ℝ} {gf : Fin nv → Fin nv → ℝ} {go : Fin nv → Fin nv → Fin nv → ℝ}

/-- the faces at `x` without those at the neighbour `v` and the one across the edge from `x` to the next neighbour of `v` -/
theorem st_rest (r : T.Regular) (c : Cost T p) {v x : Fin nv} (e : T.edge v x) {n : ℕ} (hn : (T.nbr x).card = n + 4) :
    ∑ j ∈ range n, p x (lk T x v (2 + j)) = st T p x - p v x - p x v - p (T.turn v x) x - p x (T.turn x v) := by
  have e' := r.rev e
  have last : lk T x v (n + 3) = T.turn v x := by
    have := lk_last r e
    rw [hn, lk_succ, lk_zero, show n + 4 - 1 = n + 3 by omega] at this; exact this
  have a : p x (lk T x v (n + 3)) = p v x := by rw [last]; exact c.rot _ _ e
  have b : p x (lk T x v (n + 2)) = p (T.turn v x) x := by
    have := c.rot2 r (lk_edge r e' (n + 2))
    rw [← lk_succ, show n + 2 + 1 = n + 3 by ring, last] at this; exact this.symm
  have s : st T p x = ∑ k ∈ range (n + 4), p x (lk T x v k) := by unfold st; rw [sum_lk r e' fun y => p x y, hn]
  rw [s, sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ', a, b, lk_zero, show lk T x v (0 + 1) = T.turn x v from lk_succ 0,
    sum_congr rfl fun j _ => by rw [show 2 + j = j + 1 + 1 by ring]]
  ring

theorem Wr_eq (r : T.Regular) (c : Cost T p) {v u : Fin nv} (e : T.edge v u) {w be ga : List ℕ} {al : ℕ} (hw : Word T v u w) (ha : (al : ℝ) = I v)
    (hb : ∀ i < w.length, (nth be i : ℝ) = go v (lk T v u i) (lk T v u (i + 1))) (hg : ∀ i < w.length, (nth ga i : ℝ) = gf v (lk T v u i)) :
    Wr T p v u w be ga al = Fw T p I gf go v := by
  obtain ⟨hd, hw⟩ := hw
  unfold Wr Fw st
  rw [mul_sum, ← sum_add_distrib, sum_lk r e, hd]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have h := st_rest r c (lk_edge r e i) (n := nth w i) (by rw [nth_eq]; exact hw i hi)
  rw [h, ha, hb i hi, hg i hi, lk_succ]
  unfold st; ring

end Tammes.Star
