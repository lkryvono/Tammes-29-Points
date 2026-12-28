import Tammes.StarSum

/-! # Prices of stars with weights, the combinatorial part (worker B)

`Fw v`: the faces at `v` with the weight `I v`, the face across the rim edge `x y` of the star of `v` with the weight `go v x y`, every other face at the neighbour `x` with the weight `gf v x`.
`sum_Fw`: summed over all `v` every dart `x u` gets the coefficient `Cw x u` of the corner of its face at `x`. `sum_Fw_le`: if `Cw ≤ K` up to a transfer `u` between the three corners of a face,
the sum of all `Fw v` is at most `K` times the sum over all darts, that is `3 K` times the sum over all faces. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas
variable {nv : ℕ} (T : Atlas nv) (p : Fin nv → Fin nv → ℝ) (I : Fin nv → ℝ) (gf : Fin nv → Fin nv → ℝ) (go : Fin nv → Fin nv → Fin nv → ℝ)

/-- the weighted cost of the star of `v` with its second ring -/
def Fw (v : Fin nv) : ℝ :=
  I v * st T p v + ∑ x ∈ T.nbr v, (go v x (T.turn v x) * p (T.turn v x) x + gf v x * (st T p x - p v x - p x v - p (T.turn v x) x - p x (T.turn x v)))
/-- the weight of the face left of `x → u` that is counted at its corner `x` -/
def Cw (x u : Fin nv) : ℝ :=
  I x + ∑ v ∈ T.nbr x, gf v x - gf u x - gf (T.turn x u) x - gf (T.turn u x) x - gf (T.turn x (T.turn x u)) x + (go (T.turn u x) x u + go (T.turn x (T.turn x u)) x (T.turn x u)) / 2

variable {T p I gf go}

theorem sum_Fw (r : T.Regular) (c : Cost T p) (gs : ∀ v x y, go v x y = go v y x) : ∑ v, Fw T p I gf go v = ds T fun x u => Cw T I gf go x u * p x u := by
  have cy {x u : Fin nv} (e : T.edge x u) : T.turn (T.turn x u) x = u := (r.corner e).c.next
  have s1 : ∑ v, I v * st T p v = ds T fun x u => I x * p x u := (ds_left I p).symm
  have s2 : ds T (fun v x => gf v x * st T p x) = ds T fun x u => (∑ v ∈ T.nbr x, gf v x) * p x u := by
    rw [← ds_rev r, ds_left (fun x => ∑ v ∈ T.nbr x, gf v x) p]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]; rfl
  have s3 : ds T (fun v x => gf v x * p v x) = ds T fun x u => gf (T.turn x u) x * p x u := by
    rw [← ds_turn2 r fun v x => gf v x * p v x]
    exact ds_congr fun x u e => by rw [c.rot2 r e]
  have s4 : ds T (fun v x => gf v x * p x v) = ds T fun x u => gf u x * p x u := (ds_rev r fun v x => gf v x * p x v).symm
  have s5 : ds T (fun v x => gf v x * p x (T.turn x v)) = ds T fun x u => gf (T.turn u x) x * p x u := by
    rw [← ds_rev r, ← ds_next r fun x u => gf (T.turn u x) x * p x u]
    exact ds_congr fun x v e => by rw [cy e]
  have s6 (G : Fin nv → Fin nv → ℝ) : ds T (fun v x => G v x * p (T.turn v x) x) = ds T fun x u => G (T.turn x (T.turn x u)) x * p x u := by
    rw [← ds_rev r, ← ds_next r fun x v => G v x * p (T.turn v x) x, ← ds_next r fun x z => G (T.turn x z) x * p (T.turn (T.turn x z) x) x]
    refine ds_congr fun x u e => ?_
    rw [cy (r.rev (r.corner e).yx), c.rot2 r e]
  have s7 : ds T (fun v x => go v x (T.turn v x) * p (T.turn v x) x) = ds T fun x u => go (T.turn x (T.turn x u)) x (T.turn x u) * p x u := by
    rw [s6 fun v x => go v x (T.turn v x)]
    refine ds_congr fun x u e => ?_
    rw [cy (r.rev (r.corner e).yx)]
  have s8 : ds T (fun v x => go v x (T.turn v x) * p (T.turn v x) x) = ds T fun x u => go (T.turn u x) x u * p x u := by
    rw [← ds_turn2 r fun v x => go v x (T.turn v x) * p (T.turn v x) x, ← ds_rev r fun x u => go (T.turn x u) x (T.turn (T.turn x u) x) * p (T.turn (T.turn x u) x) x]
    refine ds_congr fun x u e => ?_
    rw [cy (r.rev e), gs]
  have a : ∑ v, Fw T p I gf go v = ∑ v, I v * st T p v + (ds T (fun v x => go v x (T.turn v x) * p (T.turn v x) x) + (ds T (fun v x => gf v x * st T p x)
      - ds T (fun v x => gf v x * p v x) - ds T (fun v x => gf v x * p x v) - ds T (fun v x => gf v x * p (T.turn v x) x) - ds T (fun v x => gf v x * p x (T.turn x v)))) := by
    simp only [← ds_sub, ← ds_add]
    unfold Fw ds
    rw [sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_)
    ring
  have b : ds T (fun x u => Cw T I gf go x u * p x u) = ds T (fun x u => I x * p x u) + ds T (fun x u => (∑ v ∈ T.nbr x, gf v x) * p x u) - ds T (fun x u => gf u x * p x u)
      - ds T (fun x u => gf (T.turn x u) x * p x u) - ds T (fun x u => gf (T.turn u x) x * p x u) - ds T (fun x u => gf (T.turn x (T.turn x u)) x * p x u)
      + (ds T (fun x u => go (T.turn u x) x u * p x u) + ds T (fun x u => go (T.turn x (T.turn x u)) x (T.turn x u) * p x u)) / 2 := by
    simp only [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, ← ds_mul, ← ds_add, ← ds_sub]
    refine ds_congr fun x u _ => ?_
    unfold Cw; ring
  rw [a, b, s1, s2, s3, s4, s5, s6 gf, ← s7, ← s8]; ring

/-- transfers between the corners of a face have the sum zero -/
theorem ds_zero (r : T.Regular) {w : Fin nv → Fin nv → Fin nv → ℝ} (ws : ∀ x y z, T.Tri x y z → w x y z + w y z x + w z x y = 0) : ds T (fun v x => w v x (T.turn v x)) = 0 := by
  have a := ds_three r fun v x => w v x (T.turn v x)
  have b : ds T (fun x y => w x y (T.turn x y) + w y (T.turn x y) (T.turn y (T.turn x y)) + w (T.turn x y) x (T.turn (T.turn x y) x)) = ds T fun _ _ => 0 :=
    ds_congr fun x y e => by rw [(r.corner e).b.next, (r.corner e).c.next, ws _ _ _ (r.corner e)]
  rw [b] at a; simp [ds] at a ⊢; exact a

/-- **The weighted stars together cost at most `K` times the sum over all darts.** -/
theorem sum_Fw_le (r : T.Regular) (c : Cost T p) (gs : ∀ v x y, go v x y = go v y x) {K : ℝ} {u w : Fin nv → Fin nv → Fin nv → ℝ}
    (us : ∀ x y z, T.Tri x y z → u x y z + u y z x + u z x y = 0) (ws : ∀ x y z, T.Tri x y z → w x y z + w y z x + w z x y = 0)
    (h : ∀ x y, T.edge x y → Cw T I gf go x y ≤ K + u x y (T.turn x y)) :
    ∑ v, (Fw T p I gf go v + ∑ x ∈ T.nbr v, w v x (T.turn v x)) ≤ K * ds T p := by
  have a : ds T (fun v x => u v x (T.turn v x) * p v x) = 0 := by
    have a := ds_three r fun v x => u v x (T.turn v x) * p v x
    have b : ds T (fun x y => u x y (T.turn x y) * p x y + u y (T.turn x y) (T.turn y (T.turn x y)) * p y (T.turn x y)
        + u (T.turn x y) x (T.turn (T.turn x y) x) * p (T.turn x y) x) = ds T fun _ _ => 0 := ds_congr fun x y e => by
      rw [(r.corner e).b.next, (r.corner e).c.next, c.rot _ _ e, c.rot2 r e, ← add_mul, ← add_mul, us _ _ _ (r.corner e), zero_mul]
    rw [b] at a; simp [ds] at a ⊢; exact a
  have b : ∑ v, ∑ x ∈ T.nbr v, w v x (T.turn v x) = 0 := ds_zero r ws
  rw [sum_add_distrib, b, add_zero, sum_Fw r c gs, ← ds_mul, ← add_zero (ds T fun x u => K * p x u), ← a, ← ds_add]
  refine ds_le fun x u e => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h x u e) (c.pos x u e)

end Tammes.Star
