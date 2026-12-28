import Tammes.MainCases
import Tammes.GeoMain
import N29.Ref
import N29.Base

/-! # 29 points: the main theorem from the open statements

`Rest29`: what has to be proved. The existence of the reference is in N29/Ref.lean. The point number 9 is free: "near" and "unique" are statements about the inner products on the
hull edges between the other 28 points, the core. -/

namespace N29
open Tammes Hull27
open scoped RealInnerProductSpace

/-- `Y` agrees with `X` on the core, after an isometry and a numbering -/
def Core (X Y : Fin 29 → V) : Prop := ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 29)), ∀ i, i ≠ 9 → R (Y (σ i)) = X i

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest29 (left : List (List (Triple 29))) (del : ℝ) : Prop where
  /-- no 30 points -/
  none : SNone 30 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 780281415948817 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- A: local uniqueness of the core -/
  unique : ∀ (c : ℝ) (X : Fin 29 → V), IsX c X → ∀ Y : Fin 29 → V, Sep c Y → Near edges faces prod del Y → ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 9 → R (Y i) = X i

/-- **The main theorem from the open statements.** -/
theorem Rest29.tammes29 {left : List (List (Triple 29))} {del : ℝ} (H : Rest29 left del) : Tammes29 := by
  refine tammes29_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 780281415948817 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := Core X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨R, e⟩ := H.unique c X h Y s n
        exact ⟨R, Equiv.refl _, e⟩) fun Y τ ⟨R, σ, e⟩ => ⟨R, σ.trans τ, e⟩
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N29
#print axioms N29.Rest29.tammes29
