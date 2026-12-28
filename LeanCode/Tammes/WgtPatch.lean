import Tammes.FaceBoxPatch
import Tammes.WgtSum

/-! # Lower bounds for weighted stars (worker B)

`Hyp.R_wgt` is `Hyp.R_box` (worker E, with intervals) for a star with its second ring whose faces have weights: `al` at the centre, `be i` for the face across the rim edge `i`, `ga i` for the
other faces at the neighbour `i`. The cost is homogeneous in `S, q, b`, so a face of weight `ω` has the bound `LF` with `S ω, q ω, b ω`. The quadratic coefficient of an edge is written as
`κ + q ω` at the side of a face of weight `ω`; `κ` is common to both sides and may be negative (`rho_pair2`). -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes.Star
open Hull27 Hull27.Atlas
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {S q b an : ℤ} {lo : Fin nv → ℝ} {Y : Fin nv → V}

/-- the quadratic coefficient at the side of a face with the coefficient `z` -/
def sh (z : ℤ) (E : Ed) : Ed := (E.1, E.2.1 + z, E.2.2)

theorem cost_mul (w : ℤ) (x u : Fin nv) : cost T c0 R g (S * w) (q * w) (b * w) 0 an lo x u = w * cost T c0 R g S q b 0 an lo x u := by
  unfold cost shr; push_cast; ring

/-- the same hull with another quadratic coefficient -/
theorem Hyp.other {e : ℤ} (H : Hyp T c0 Y R g q e lo) {z : ℤ} (h : 0 ≤ z) : Hyp T c0 Y R g z 0 lo := { H with q0 := h, e0 := le_rfl }

variable (H : Hyp T c0 Y R g q 0 lo)
local notation "P" => cost T c0 R g S q b 0 an lo
local notation "Ω" x:max u:max => oo R g x u + oo R g u x
local notation "tau" => 2 * (2 ^ 16 * Real.pi)
include H

/-- the two ends of an edge between two faces of different weights -/
theorem Hyp.rho_pair2 {x u : Fin nv} (h : T.edge x u) {m z1 z2 : ℤ} {E : Ed} (h1 : 0 ≤ E.1) (a1 : 0 ≤ E.2.1 + z1) (a2 : 0 ≤ E.2.1 + z2) :
    m * (oo R g x u + oo R g u x) ≤ rho c0 R g z1 m (sh z1 E) x u + rho c0 R g z2 m (sh z2 E.rev) u x := by
  unfold rho sh Ed.rev
  rw [H.xr h]
  have a := H.x0 h
  have c := H.conv h
  have h1 : (0 : ℝ) ≤ E.1 := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ E.2.1 + z1 := by exact_mod_cast a1
  have h3 : (0 : ℝ) ≤ E.2.1 + z2 := by exact_mod_cast a2
  have := mul_nonneg (add_nonneg (mul_nonneg h1 a) (mul_nonneg (by linarith : (0 : ℝ) ≤ E.2.1 + (z1 + z2) / 2) (sq_nonneg (xx c0 R g x u)))) c
  push_cast
  linarith

/-- the edges at a neighbour `v` of the centre `u`, without the centre and its two neighbours -/
theorem Hyp.round_w {v u : Fin nv} (k0 : T.edge v u) {n : ℕ} (hd : (T.nbr v).card = n + 4) {m zp zf zo : ℤ} {U : ℕ → Ed}
    (hU : ∀ k, k < n + 1 → 0 ≤ (U k).1 ∧ 0 ≤ (U k).2.1 + (if k = n then zo else zf) ∧ 0 ≤ (U k).2.1 + (if k = 0 then zp else zf)) :
    m * (tau - Ω v u - Ω v (lk T v u 1) - Ω v (lk T v u (n + 3))) ≤
      ∑ k ∈ range n, (rho c0 R g zf m (sh zf (U k)) v (lk T v u (2 + k)) + rho c0 R g zf m (sh zf (U (k + 1)).rev) (lk T v u (2 + k + 1)) v)
        + rho c0 R g zo m (sh zo (U n)) v (lk T v u (n + 2)) + rho c0 R g zp m (sh zp (U 0).rev) (lk T v u 2) v := by
  have a1 := H.ang v
  rw [sum_lk H.r k0, hd, sum_range_succ, sum_range_succ', sum_range_succ'] at a1
  let f : ℕ → ℝ := fun i => rho c0 R g (if i = n then zo else zf) m (sh (if i = n then zo else zf) (U i)) v (lk T v u (i + 1 + 1))
  let h : ℕ → ℝ := fun i => rho c0 R g (if i = 0 then zp else zf) m (sh (if i = 0 then zp else zf) (U i).rev) (lk T v u (i + 1 + 1)) v
  have p : ∑ i ∈ range (n + 1), (m : ℝ) * (Ω v (lk T v u (i + 1 + 1))) ≤ ∑ i ∈ range (n + 1), (f i + h i) :=
    sum_le_sum fun i hi => H.rho_pair2 (lk_edge H.r k0 _) (hU _ (mem_range.mp hi)).1 (hU _ (mem_range.mp hi)).2.1 (hU _ (mem_range.mp hi)).2.2
  rw [← mul_sum, split f h] at p
  have c2 (k : ℕ) : 2 + k = k + 1 + 1 := by ring
  have s : ∑ i ∈ range n, (f i + h (i + 1)) = ∑ k ∈ range n, (rho c0 R g zf m (sh zf (U k)) v (lk T v u (2 + k)) + rho c0 R g zf m (sh zf (U (k + 1)).rev) (lk T v u (2 + k + 1)) v) :=
    sum_congr rfl fun i hi => by
      have hi := mem_range.mp hi
      simp only [f, h, if_neg (Nat.ne_of_lt hi), if_neg (Nat.succ_ne_zero i), c2]
  rw [← s]
  have fn : f n = rho c0 R g zo m (sh zo (U n)) v (lk T v u (n + 2)) := by simp only [f, if_true]
  have h0 : h 0 = rho c0 R g zp m (sh zp (U 0).rev) (lk T v u 2) v := by simp only [h, if_true]
  rw [← fn, ← h0]
  simp only [lk_zero, zero_add] at a1 p ⊢
  rw [← a1]
  linarith

/-- **A weighted star with its second ring.** The names are those of `Hyp.R_box`; `al, be i, ga i` the weights, `bp i` the weight of the face across the rim edge before the neighbour `i`. -/
theorem Hyp.R_wgt {v u : Fin nv} (k0 : T.edge v u) {d : ℕ} (hd : (T.nbr v).card = d) {n : ℕ → ℕ} (hn : ∀ i, (T.nbr (lk T v u i)).card = n i + 4)
    {al : ℤ} {be ga bp : ℕ → ℤ} (b0 : bp d = bp 0) (bs : ∀ i < d, bp (i + 1) = be i) (a0 : 0 ≤ al) (be0 : ∀ i < d, 0 ≤ be i) (ga0 : ∀ i < d, 0 ≤ ga i)
    {m0 : ℤ} {m : ℕ → ℤ} {W Z : ℕ → Ed} {U : ℕ → ℕ → Ed} {MC MO : ℕ → ℤ} {MF : ℕ → ℕ → ℤ} (pm : m d = m 0) (pW : W d = W 0) (pU : U d = U 0)
    (hW : ∀ i < d, 0 ≤ (W i).1 ∧ 0 ≤ (W i).2.1 + q * al) (hZ : ∀ i < d, 0 ≤ (Z i).1 ∧ 0 ≤ (Z i).2.1 + q * al ∧ 0 ≤ (Z i).2.1 + q * be i)
    (hU : ∀ i < d, ∀ k, k < n i + 1 → 0 ≤ (U i k).1 ∧ 0 ≤ (U i k).2.1 + (if k = n i then q * be i else q * ga i) ∧ 0 ≤ (U i k).2.1 + (if k = 0 then q * bp i else q * ga i))
    (fC : ∀ i < d, LF T c0 R g (S * al) (q * al) (b * al) 0 an lo v (lk T v u i) (lk T v u (i + 1)) (m0 + m i) (m i + m (i + 1)) (m0 + m (i + 1))
      (sh (q * al) (W i)) (sh (q * al) (Z i)) (sh (q * al) (W (i + 1)).rev) false false false (MC i))
    (fO : ∀ i < d, LF T c0 R g (S * be i) (q * be i) (b * be i) 0 an lo (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (n i + 2)) (m i + m (i + 1)) (m i) (m (i + 1))
      (sh (q * be i) (Z i).rev) (sh (q * be i) (U i (n i))) (sh (q * be i) (U (i + 1) 0).rev) false false true (MO i))
    (fF : ∀ i < d, ∀ j < n i, LF T c0 R g (S * ga i) (q * ga i) (b * ga i) 0 an lo (lk T v u i) (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1)) (m i) 0 (m i)
      (sh (q * ga i) (U i j)) (0, q * ga i, 0) (sh (q * ga i) (U i (j + 1)).rev) false true true (MF i j)) :
    (m0 + ∑ i ∈ range d, (m i : ℝ)) * tau - ∑ i ∈ range d, ((b * al + MC i) + (b * be i + MO i) + ∑ j ∈ range (n i), ((b : ℝ) * ga i + MF i j))
      ≤ ∑ i ∈ range d, (al * P v (lk T v u i) + be i * P (lk T v u (i + 1)) (lk T v u i) + ga i * ∑ j ∈ range (n i), P (lk T v u i) (lk T (lk T v u i) v (2 + j))) := by
  have r := H.r
  let x := lk T v u
  let c := fun i => lk T (x i) v
  have xe (i : ℕ) : T.edge v (x i) := lk_edge r k0 i
  let A : ℕ → ℝ := fun i => rho c0 R g (q * al) (m0 + m i) (sh (q * al) (W i)) v (x i)
    + ∑ j ∈ range (n i), (rho c0 R g (q * ga i) (m i) (sh (q * ga i) (U i j)) (x i) (c i (2 + j)) + rho c0 R g (q * ga i) (m i) (sh (q * ga i) (U i (j + 1)).rev) (c i (2 + j + 1)) (x i))
    + rho c0 R g (q * be i) (m i) (sh (q * be i) (U i (n i))) (x i) (c i (n i + 2)) + m i * (Ω (x i) (c i (n i + 3)))
  let C : ℕ → ℝ := fun i => rho c0 R g (q * al) (m0 + m i) (sh (q * al) (W i).rev) (x i) v + rho c0 R g (q * bp i) (m i) (sh (q * bp i) (U i 0).rev) (c i 2) (x i)
    + m i * (Ω (x i) (c i 1))
  have xd : x d = x 0 := by show lk T v u d = u; rw [← hd]; exact lk_card0 r k0
  have Cd : C d = C 0 := by simp only [C, c]; rw [xd, pm, pW, pU, b0]
  have step : ∀ i ∈ range d, A i + C (i + 1) - ((b * al + MC i) + (b * be i + MO i) + ∑ j ∈ range (n i), ((b : ℝ) * ga i + MF i j))
      ≤ al * P v (x i) + be i * P (x (i + 1)) (x i) + ga i * ∑ j ∈ range (n i), P (x i) (c i (2 + j)) := by
    intro i hi
    have hi := mem_range.mp hi
    have e' := r.rev (xe i)
    have last : c i (n i + 3) = x (i + 1) := by
      have := lk_last r (xe i)
      rw [hn i, lk_succ, lk_zero, show n i + 4 - 1 = n i + 3 by omega, ← lk_succ] at this
      exact this
    have one : c (i + 1) 1 = x i := by
      have := lk_one r (xe i)
      rw [show T.turn v (x i) = x (i + 1) from (lk_succ i).symm] at this; exact this
    have tO : T.Tri (x (i + 1)) (x i) (c i (n i + 2)) := by
      have := lk_tri r e' (n i + 2)
      rw [show lk T (x i) v (n i + 2 + 1) = x (i + 1) from last] at this
      exact this.rot.rot
    have two : c (i + 1) 2 = c i (n i + 2) := by
      show lk T (x (i + 1)) v (1 + 1) = _
      rw [lk_succ, show lk T (x (i + 1)) v 1 = x i from one]; exact tO.a.next
    have g1 := fC i hi
    have g2 := fO i hi
    unfold LF at g1 g2
    rw [cost_mul] at g1 g2
    have g3 : ∑ j ∈ range (n i), (rho c0 R g (q * ga i) (m i) (sh (q * ga i) (U i j)) (x i) (c i (2 + j)) + rho c0 R g (q * ga i) (m i) (sh (q * ga i) (U i (j + 1)).rev) (c i (2 + j + 1)) (x i)
        - ((b : ℝ) * ga i + MF i j)) ≤ ga i * ∑ j ∈ range (n i), P (x i) (c i (2 + j)) := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hj := mem_range.mp hj
      have f := fF i hi j hj
      have z := (H.other (mul_nonneg H.q0 (ga0 i hi))).rho_free (lk_tri r e' (2 + j)).uy
      unfold LF at f
      rw [cost_mul] at f
      simp only [if_true, mul_zero, zero_mul, sub_zero, Int.cast_zero, Int.cast_mul] at f
      simp only [x, c]
      linarith
    have z := H.rho_pair2 (lk_tri r k0 i).uy (m := m i + m (i + 1)) (hZ i hi).1 (hZ i hi).2.1 (hZ i hi).2.2
    simp only [zero_mul, sub_zero, Int.cast_zero, Int.cast_mul] at g1 g2
    rw [sum_sub_distrib] at g3
    simp only [A, C]
    rw [last, one, two, bs i hi]
    simp only [x, c] at g1 g2 g3 z ⊢
    push_cast at g1 g2 g3 z ⊢
    linarith
  have fin : ∀ i ∈ range d, m0 * (Ω v (x i)) + m i * tau ≤ A i + C i := by
    intro i hi
    have hi := mem_range.mp hi
    have s := H.rho_pair2 (xe i) (m := m0 + m i) (hW i hi).1 (hW i hi).2 (hW i hi).2
    have t := H.round_w (r.rev (xe i)) (hn i) (m := m i) (hU i hi)
    simp only [A, C]
    simp only [c]
    push_cast at s
    linarith
  have s1 := sum_le_sum step
  have s2 := sum_le_sum fin
  rw [sum_sub_distrib, sum_add_distrib, shift C Cd, ← sum_add_distrib] at s1
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at s2
  have a1 := H.ang v
  rw [sum_lk r k0, hd] at a1
  refine le_trans ?_ s1
  rw [← sum_add_distrib, a1] at s2
  simp only [sum_add_distrib] at s2 ⊢
  linarith

end Tammes.Star
