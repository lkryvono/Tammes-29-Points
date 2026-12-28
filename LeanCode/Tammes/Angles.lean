import Tammes.Model
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Data.Set.Card

/-! # From inner products to angles

`Sep c Y` speaks about inner products; the final theorems speak about angular distances. For unit vectors the angular distance is `arccos` of the inner
product, so "distance at least `arccos c`" is "inner product at most `c`". -/

namespace Tammes.Angles
open Tammes
open scoped RealInnerProductSpace

variable {c : ℝ}

theorem angle_eq {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : InnerProductGeometry.angle x y = Real.arccos ⟪x, y⟫ := by
  unfold InnerProductGeometry.angle; rw [hx, hy]; norm_num

theorem abs_inner_le {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : -1 ≤ ⟪x, y⟫ ∧ ⟪x, y⟫ ≤ 1 := by
  have := abs_real_inner_le_norm x y
  rw [hx, hy, one_mul] at this
  exact abs_le.mp this

theorem le_iff (c0 : 0 < c) (c1 : c < 1) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.arccos c ≤ InnerProductGeometry.angle x y ↔ ⟪x, y⟫ ≤ c := by
  rw [angle_eq hx hy]
  exact Real.strictAntiOn_arccos.le_iff_ge ⟨by linarith, c1.le⟩ (abs_inner_le hx hy)

theorem ge_iff (c0 : 0 < c) (c1 : c < 1) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    InnerProductGeometry.angle x y ≤ Real.arccos c ↔ c ≤ ⟪x, y⟫ := by
  rw [angle_eq hx hy]
  exact Real.strictAntiOn_arccos.le_iff_ge (abs_inner_le hx hy) ⟨by linarith, c1.le⟩

theorem lt_iff (c0 : 0 < c) (c1 : c < 1) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.arccos c < InnerProductGeometry.angle x y ↔ ⟪x, y⟫ < c := by
  rw [← not_le, ge_iff c0 c1 hx hy, not_le]

theorem eq_iff (c0 : 0 < c) (c1 : c < 1) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    InnerProductGeometry.angle x y = Real.arccos c ↔ ⟪x, y⟫ = c := by
  rw [le_antisymm_iff, le_iff c0 c1 hx hy, ge_iff c0 c1 hx hy, le_antisymm_iff, and_comm]

variable {N : ℕ}

theorem sep_iff (c0 : 0 < c) (c1 : c < 1) {Y : Fin N → V} (hY : ∀ i, ‖Y i‖ = 1) :
    (∀ i j, i ≠ j → Real.arccos c ≤ InnerProductGeometry.angle (Y i) (Y j)) ↔ Sep c Y :=
  ⟨fun h => ⟨hY, fun i j e => (le_iff c0 c1 (hY i) (hY j)).mp (h i j e)⟩, fun h i j e => (le_iff c0 c1 (hY i) (hY j)).mpr (h.2 i j e)⟩

theorem contacts (c0 : 0 < c) (c1 : c < 1) {Y : Fin N → V} (hY : ∀ i, ‖Y i‖ = 1) :
    {p : Fin N × Fin N | p.1 < p.2 ∧ InnerProductGeometry.angle (Y p.1) (Y p.2) = Real.arccos c}
      = {p : Fin N × Fin N | p.1 < p.2 ∧ ⟪Y p.1, Y p.2⟫ = c} := by
  ext p; exact and_congr_right fun _ => eq_iff c0 c1 (hY _) (hY _)

theorem exists_contact {Y : Fin N → V} {n : ℕ} (h : {p : Fin N × Fin N | p.1 < p.2 ∧ ⟪Y p.1, Y p.2⟫ = c}.ncard = n) (n0 : 0 < n) :
    ∃ i j, i ≠ j ∧ ⟪Y i, Y j⟫ = c := by
  obtain ⟨p, hp⟩ : {p : Fin N × Fin N | p.1 < p.2 ∧ ⟪Y p.1, Y p.2⟫ = c}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro e; rw [e, Set.ncard_empty] at h; omega
  exact ⟨p.1, p.2, hp.1.ne, hp.2⟩

/-- a configuration congruent to one with a contact has a pair at distance at most `arccos c` -/
theorem pair_le (c0 : 0 < c) (c1 : c < 1) {X Y : Fin N → V} (hY : ∀ i, ‖Y i‖ = 1) (h : ∃ i j, i ≠ j ∧ ⟪X i, X j⟫ = c) (co : Congruent Y X) :
    ∃ i j, i ≠ j ∧ InnerProductGeometry.angle (Y i) (Y j) ≤ Real.arccos c := by
  obtain ⟨i, j, ne, e⟩ := h
  obtain ⟨R, σ, h⟩ := co
  refine ⟨σ.symm i, σ.symm j, σ.symm.injective.ne ne, (ge_iff c0 c1 (hY _) (hY _)).mpr ?_⟩
  rw [h, h, LinearIsometryEquiv.inner_map_map, σ.apply_symm_apply, σ.apply_symm_apply, e]

/-- if all configurations with distances at least `arccos c` have a pair at distance at most `arccos c`, then all configurations have one -/
theorem exists_pair (c0 : 0 < c) (c1 : c < 1) {Y : Fin N → V} (hY : ∀ i, ‖Y i‖ = 1)
    (h : Sep c Y → ∃ i j, i ≠ j ∧ InnerProductGeometry.angle (Y i) (Y j) ≤ Real.arccos c) :
    ∃ i j, i ≠ j ∧ InnerProductGeometry.angle (Y i) (Y j) ≤ Real.arccos c := by
  by_contra no
  have no' := no
  push Not at no'
  exact no (h ((sep_iff c0 c1 hY).mp fun i j e => (no' i j e).le))

theorem Sep.congruent {X Y : Fin N → V} (s : Sep c X) (co : Congruent Y X) : Sep c Y := by
  obtain ⟨R, σ, e⟩ := co
  refine ⟨fun i => by rw [e, R.norm_map]; exact s.1 _, fun i j ne => ?_⟩
  rw [e, e, LinearIsometryEquiv.inner_map_map]
  exact s.2 _ _ (σ.injective.ne ne)

end Tammes.Angles
