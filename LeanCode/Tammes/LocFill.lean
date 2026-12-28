import Tammes.LocHoles

/-! # Exchanged edges (worker D)

A triangulation that differs from that of the reference by exchanged diagonals of quadrilaterals leads to bounds for the inner products of the common edges only. `Inst.fill`: the inner product of the missing edge
and the orientation of its two faces follow from the angles at a vertex of the quadrilateral; these are the steps of `Tammes/LocHoles.lean`. So the configuration is near the reference in the sense of all its edges and faces. -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

/-- the elements of `L` are those of `A`, in the same order, and some of `B` -/
theorem mem_split {α : Type} [DecidableEq α] {L A B : List α} (h : L.filter (fun x => !(B.elem x)) = A) : ∀ x ∈ L, x ∈ A ∨ x ∈ B := fun x hx => by
  by_cases k : B.elem x = true
  · exact Or.inr (List.elem_iff.mp k)
  · left; rw [← h]; exact List.mem_filter.mpr ⟨hx, by simpa using k⟩

/-- **From the edges `E'` and faces `M'` that are known (size `p / q`) to the edges `E''` and faces `M''` (size `pd / q`).** `s`: numbers of the points of `D`; `E1`, `M1`: the new edges and faces. -/
theorem Inst.fill (D : Inst) (H : Holes) (q0 : 0 < D.q) (h4 : D.holesOk H = true) {N' : ℕ}
    {table : Fin N' → Fin 3 → ℤ} {K Z : List (ℕ × ℕ)} {lo hi : ℕ} {c : ℝ} {X : Fin N' → V} (hX : RefK.IsRef table K Z lo hi c X) (s : Fin D.N → Fin N')
    (inj : ∀ i j, i ≠ j → s i ≠ s j) (hs : ∀ i m, table (s i) m = co D.T i m)
    (hK : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → (((s i : ℕ), (s j : ℕ)) ∈ K ∨ ((s j : ℕ), (s i : ℕ)) ∈ K) ∧ i ≠ j)
    {E0 : List (Fin D.N × Fin D.N)} (hE0 : (E0.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = H.E0) (size0 : ∀ e ∈ E0, D.size e.1 e.2 = D.p)
    {M0 : List (Triple D.N)} (hM0 : (M0.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = H.M0)
    {E' : List (Fin N' × Fin N')} (sE : ∀ e ∈ E0, (s e.1, s e.2) ∈ E') {M' : List (Triple N')} (sM : ∀ f ∈ M0, (s f.1, s f.2.1, s f.2.2) ∈ M')
    {E'' : List (Fin N' × Fin N')} {M'' : List (Triple N')} {E1 : List (Fin D.N × Fin D.N)} {M1 : List (Triple D.N)}
    (hE1 : ∀ e ∈ E1, has e.1 e.2 D.E = true) (hM1 : ∀ f ∈ M1, ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) ∈ D.M)
    (hE : ∀ e ∈ E'', e ∈ E' ∨ e ∈ E1.map fun e => (s e.1, s e.2)) (hM : ∀ f ∈ M'', f ∈ M' ∨ f ∈ M1.map fun f => (s f.1, s f.2.1, s f.2.2))
    {del del' : ℝ} (hdel : del = (D.p : ℝ) / D.q) (le : D.p ≤ D.pd) (hdel' : del' = (D.pd : ℝ) / D.q) {Y : Fin N' → V} (hY : Sep c Y)
    (near : Near E' M' (fun i j => (RefK.tp table i j : ℝ) / 10 ^ 24) del Y) : Near E'' M'' (fun i j => (RefK.tp table i j : ℝ) / 10 ^ 24) del' Y := by
  obtain ⟨n1, e, he, n2⟩ := near
  have uX : ∀ i, ‖(fun i => X (s i)) i‖ = 1 := fun i => hX.sph _
  have hT : NearT D.T (fun i => X (s i)) := fun i m => by
    have h := hX.tab (s i) m
    rw [hs] at h; exact h.le
  have hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X (s i), X (s j)⟫ = c ∧ i ≠ j := fun i j h => ⟨by
    rcases (hK i j h).1 with h | h
    · exact hX.con _ _ h
    · rw [real_inner_comm]; exact hX.con _ _ h, (hK i j h).2⟩
  have sY : Sep c (fun i => Y (s i)) := ⟨fun i => hY.1 _, fun i j ij => hY.2 _ _ (inj i j ij)⟩
  have tpg (i j : Fin D.N) : RefK.tp table (s i) (s j) = gr D.T i j := by
    unfold RefK.tp gr
    rw [hs, hs, hs, hs, hs, hs]; rfl
  have A : D.Kn (fun i => Y (s i)) H.E0 := by
    rw [← hE0]
    refine Inst.Kn.of_list fun f hf => ?_
    have := n1 _ (sE f hf)
    rw [size0 f hf, ← hdel, ← tpg]
    exact this
  have oM {Z : Fin D.N → V} {t : ℝ} {L : List (Triple D.N)} (h : ∀ f ∈ L, 0 < t * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) :
      ∀ f ∈ L.map (fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))), 0 < t * det3 (ex Z f.1) (ex Z f.2.1) (ex Z f.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    simp only [ex_val]; exact h g hg
  unfold Inst.holesOk at h4
  rw [Bool.and_eq_true, all_iff] at h4
  have F : KnF (ex fun i => X (s i)) (ex fun i => Y (s i)) e (H.M0.flatMap Inst.rot) := by
    intro g hg
    obtain ⟨f, hf, hg⟩ := List.mem_flatMap.mp hg
    refine KnF.rot ⟨?_, ?_⟩ g hg
    · have q := h4.1 f hf
      rw [← hM0] at hf
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
      dsimp only at q ⊢
      rw [ex_val, ex_val, ex_val, one_mul]
      exact dt_sound (T := D.T) hT uX g.1 g.2.1 g.2.2 q
    · rw [← hM0] at hf
      exact oM (Z := fun i => Y (s i)) (fun f hf => n2 _ (sM f hf)) f hf
  obtain ⟨kE, kM⟩ := run_sound q0 uX hT hC sY he H.steps _ _ A F h4.2
  have q1 : (0 : ℝ) < D.q := by exact_mod_cast q0
  have le' : (D.p : ℝ) ≤ D.pd := by exact_mod_cast le
  have dd : del ≤ del' := by rw [hdel, hdel']; exact div_le_div_of_nonneg_right le' q1.le
  have sz (i j : ℕ) : (D.size i j : ℝ) / D.q ≤ del' := by
    rw [hdel']
    refine div_le_div_of_nonneg_right ?_ q1.le
    unfold Inst.size
    split
    · exact le_rfl
    · exact le'
  refine ⟨fun f hf => ?_, e, he, fun f hf => ?_⟩
  · rcases hE f hf with h | h
    · exact (n1 f h).trans dd
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      obtain ⟨a, b, ha, hb, k⟩ := kE g.1 g.2 (hE1 g hg)
      obtain rfl := Fin.ext ha
      obtain rfl := Fin.ext hb
      rw [← tpg] at k
      exact k.trans (sz _ _)
  · rcases hM f hf with h | h
    · exact n2 f h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      have := kM _ (hM1 g hg)
      dsimp only at this
      rwa [ex_val, ex_val, ex_val] at this
end Tammes.Loc.K
#print axioms Tammes.Loc.K.Inst.fill
