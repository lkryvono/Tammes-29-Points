import Tammes.LocHoles
import N29.LocK
import N29.Main

/-! # 29 points: local uniqueness of the core

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `1303 / 1000000` from those of the reference (and with the same orientation of
the `faces`) agrees with the reference, up to an orthogonal map, on all points except the free one, 9. This is the field `unique` of `Rest29`. The triangulation of
the core has edges that are not in the hull of all points; their products are determined first (`Tammes/LocHoles.lean`). -/

namespace N29
open Tammes
open scoped RealInnerProductSpace

/-- the points of the core -/
def clab : Fin 28 → Fin 29 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]
/-- edges and faces of the triangulation of the core that belong to the hull of all points -/
def E0 : List (Fin 28 × Fin 28) := (LocData.holes.E0).filterMap fun e => if h : e.1 < 28 ∧ e.2 < 28 then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
def fin3 (L : List (ℕ × ℕ × ℕ)) : List (Triple 28) :=
  L.filterMap fun e => if h : e.1 < 28 ∧ e.2.1 < 28 ∧ e.2.2 < 28 then some (⟨e.1, h.1⟩, ⟨e.2.1, h.2.1⟩, ⟨e.2.2, h.2.2⟩) else none

theorem clab_surj : ∀ i : Fin 29, i ≠ 9 → ∃ j, clab j = i := by decide +kernel
theorem clab_inj : ∀ i j : Fin 28, i ≠ j → clab i ≠ clab j := by decide +kernel
theorem clab_table : ∀ (i : Fin 28) (m : Fin 3), table (clab i) m = Loc.K.co LocData.inst.T i m := by decide +kernel
theorem clab_con : ∀ i j : Fin 28, ((i : ℕ), (j : ℕ)) ∈ LocData.inst.C →
    (((clab i : ℕ), (clab j : ℕ)) ∈ contacts ∨ ((clab j : ℕ), (clab i : ℕ)) ∈ contacts) ∧ i ≠ j := by decide +kernel
theorem clab_size : ∀ e ∈ E0, LocData.inst.size e.1 e.2 = LocData.inst.p := by
  have h : ∀ e ∈ E0, Loc.K.has e.1 e.2 LocData.inst.Dg = false := by decide +kernel
  intro e he; unfold Loc.K.Inst.size; rw [h e he]
theorem clab_edges : ∀ e ∈ E0, (clab e.1, clab e.2) ∈ edges := by decide +kernel
theorem clab_faces : ∀ f ∈ fin3 LocData.holes.M0, (clab f.1, clab f.2.1, clab f.2.2) ∈ faces := fun f hf => by
  have h : ((fin3 LocData.holes.M0).all fun f => faces.elem (clab f.1, clab f.2.1, clab f.2.2)) = true := by decide +kernel
  exact List.elem_iff.mp (List.all_eq_true.mp h f hf)

theorem local_unique (c : ℝ) (X : Fin 29 → V) (H : IsX c X) (Y : Fin 29 → V) (hY : Sep c Y) (near : Near edges faces prod (1303 / 1000000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 9 → R (Y i) = X i := by
  obtain ⟨R, h⟩ := LocData.inst.unique_part LocData.holes loc1 loc2 loc3 loc4 H clab clab_inj clab_table clab_con
    (M := fin3 LocData.inst.M) (by decide +kernel) (E0 := E0) (by decide +kernel) clab_size (M0 := fin3 LocData.holes.M0) (by decide +kernel)
    (E' := edges) clab_edges (M' := faces) clab_faces (by norm_num [LocData.inst]) hY near
  refine ⟨R.symm, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := clab_surj i hi
  rw [h j, R.symm_apply_apply]

end N29
#print axioms N29.local_unique
