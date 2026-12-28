import Tammes.RefCase
import Tammes.Angles
import N29.RefData
import N29.Base

/-! # 29 points: the reference configuration exists

`refData` describes the 28 points of the core. The free point, number 9, is a rational unit vector near the table.
Everything in `Tammes29` except the uniqueness. -/

noncomputable section
namespace N29
open Finset Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- the 54 contacts -/
def contacts : List (ℕ × ℕ) := [(0, 6), (0, 8), (0, 14), (0, 15), (0, 28), (1, 7), (1, 19), (1, 27), (2, 6), (2, 17), (2, 27), (3, 11), (3, 17), (3, 21),
  (4, 11), (4, 13), (4, 22), (4, 23), (5, 8), (5, 16), (5, 22), (6, 15), (7, 10), (7, 21), (8, 14), (8, 15), (8, 23), (10, 19),
  (10, 20), (10, 24), (11, 13), (11, 18), (11, 21), (12, 16), (12, 19), (12, 24), (12, 28), (13, 17), (13, 25), (14, 16), (14, 28), (15, 23),
  (15, 25), (16, 26), (17, 25), (18, 21), (18, 22), (18, 26), (19, 27), (20, 21), (20, 24), (22, 26), (24, 26), (27, 28)]

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 54 contacts, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 29 → V) : Prop := IsRef table contacts [] 780281415948617 780281415948817 c X

/-- the numbers of the points of the core -/
def lab : Fin 28 → Fin 29 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]
/-- the inverse of `lab` -/
def pos : Fin 29 → Fin 28 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def z9 : V := WithLp.toLp 2 ![13703963129319600000000000000 / 14696595121530727920364134053, -5303404878469272079635865947 / 14696595121530727920364134053, 255341754278600000000000000 / 14696595121530727920364134053]

theorem z9_norm : ‖z9‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp only [z9, Real.norm_eq_abs, sq_abs]
  simp; norm_num
theorem z9_tab : ∀ m, |z9 m - (table 9 m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
  have e : table 9 = ![932458369847, -360859425916, 17374211657] := rfl
  intro m; rw [e, abs_lt]; fin_cases m <;> constructor <;> norm_num [z9]

theorem table_eq : ∀ (i : Fin 28) (m : Fin 3), table (lab i) m = at2 refData.T i m := by decide +kernel
theorem core : ∃ (c : ℝ) (Y : Fin 28 → V), IsRef (fun i => table (lab i)) refData.K [] 780281415948617 780281415948817 c Y :=
  refData.exists_ref refData_ok (N := 28) rfl table_eq

theorem lab_pos : ∀ i : Fin 29, i ≠ 9 → lab (pos i) = i := by decide
theorem con_core : ∀ i j : Fin 29, ((i : ℕ), (j : ℕ)) ∈ contacts → i ≠ 9 ∧ j ≠ 9 ∧ ((pos i : ℕ), (pos j : ℕ)) ∈ refData.K := by decide +kernel
theorem sep_core : ∀ i j : Fin 29, (i < j ∧ ((i : ℕ), (j : ℕ)) ∉ contacts ∧ (i ≠ 9 ∧ j ≠ 9)) →
    pos i < pos j ∧ ((pos i : ℕ), (pos j : ℕ)) ∉ refData.K := by decide +kernel
theorem sep_free : ∀ i j : Fin 29, i < j → (i = 9 ∨ j = 9) → tp table i j ≤ 778443 * 10 ^ 18 := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 29 → V), IsX c X := by
  obtain ⟨c, Y, H⟩ := core
  let X (i : Fin 29) : V := if i = 9 then z9 else Y (pos i)
  have xz : X 9 = z9 := rfl
  have xc {i : Fin 29} (a : i ≠ 9) : X i = Y (pos i) := by simp only [X, if_neg a]
  have sph : OnSphere X := by
    intro i
    by_cases a : i = 9
    · rw [a, xz, z9_norm]
    rw [xc a]; exact H.sph _
  have tab : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
    intro i m
    by_cases a : i = 9
    · rw [a, xz]; exact z9_tab m
    have := H.tab (pos i) m
    rw [lab_pos i a] at this
    rw [xc a]; exact this
  refine ⟨c, X, H.lo, H.hi, sph, tab, fun i j h => ?_, fun i j ij h _ => ?_⟩
  · obtain ⟨a, b, k⟩ := con_core i j h
    rw [xc a, xc b]; exact H.con _ _ k
  · by_cases f : i = 9 ∨ j = 9
    · have p := (abs_le.mp (prod_near sph tab i j)).2
      have t : (tp table i j : ℝ) ≤ 778443 * 10 ^ 18 := by exact_mod_cast sep_free i j ij f
      have l := H.lo
      norm_num at p l t ⊢
      linarith
    · push Not at f
      obtain ⟨lt, k⟩ := sep_core i j ⟨ij, h, f⟩
      rw [xc f.1, xc f.2]; exact H.sep _ _ lt k (by simp)

variable {c : ℝ} {X : Fin 29 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.ncard (H : IsX c X) : {p : Fin 29 × Fin 29 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 54 := IsRef.card H id (by decide) (by decide +kernel)
theorem no_contact : ∀ i : Fin 29, ¬ IsRef.In contacts 9 i := by decide
theorem IsX.free (H : IsX c X) : ∀ i, i ≠ 9 → ⟪X 9, X i⟫ < c :=
  fun i h => lt_of_le_of_ne (H.pair h.symm (by simp [IsRef.In])).1 fun e => no_contact i ((H.pair h.symm (by simp [IsRef.In])).2.mp e)

/-- the configurations of the theorem have inner products at most `c` -/
theorem IsX.fill (H : IsX c X) {y : V} (h1 : ‖y‖ = 1) (a : ∀ i, i ≠ 9 → ⟪y, X i⟫ ≤ c) : Sep c (fill X y) := by
  refine ⟨fun i => ?_, fun i j ij => ?_⟩
  · unfold N29.fill; split_ifs
    · exact h1
    · exact H.sph i
  · unfold N29.fill
    split_ifs with a1 a2 a3
    · exact absurd (a1.trans a2.symm) ij
    · exact a j a2
    · rw [real_inner_comm]; exact a i a1
    · exact H.sepc.2 i j ij

/-- The theorem follows from the uniqueness of the core: a configuration `Y` with inner products at most `c` agrees with `X` on the core, after an
isometry and a numbering. -/
theorem tammes29_of_unique (u : ∀ (c : ℝ) (X : Fin 29 → V), IsX c X → ∀ Y : Fin 29 → V, Sep c Y →
    ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 29)), ∀ i, i ≠ 9 → R (Y (σ i)) = X i) : Tammes29 := by
  obtain ⟨c, X, H⟩ := exists_X
  refine ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.ncard, H.free, fun Y => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨R, σ, e⟩ := u c X H Y s
    have p {i j : Fin 29} (ij : i ≠ j) : ⟪R (Y (σ i)), R (Y (σ j))⟫ ≤ c := by
      rw [LinearIsometryEquiv.inner_map_map]; exact s.2 _ _ (σ.injective.ne ij)
    refine ⟨R (Y (σ 9)), by rw [LinearIsometryEquiv.norm_map]; exact s.1 _, fun i a => ?_, R.symm, σ.symm, fun i => ?_⟩
    · rw [← e i a]; exact p (Ne.symm a)
    · have : N29.fill X (R (Y (σ 9))) (σ.symm i) = R (Y i) := by
        unfold N29.fill
        split_ifs with a
        · rw [← a, Equiv.apply_symm_apply]
        · rw [← e _ a, Equiv.apply_symm_apply]
      rw [this, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨y, h1, a, cg⟩
    exact Angles.Sep.congruent (H.fill h1 a) cg

end N29
#print axioms N29.tammes29_of_unique
