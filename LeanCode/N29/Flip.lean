import N29.Final
import Tammes.LocFill

/-! # 29 points: triangulations that lead to the reference (worker D)

Three triangulations contain configurations next to the best one: that of the reference, and two that differ from it by one or two exchanged edges (numbers 26018 and 22). The two are not excluded for inner products
up to `c0`; it is proved that each of their configurations with inner products up to the best value agrees with the reference (`Good29`). `tammes29_good` is the last step of the proof with `Good29` in the place of
`SOut c0`; the statement of the main theorem is the same. -/

namespace N29
open Tammes Tammes.CertK Hull27

/-- every configuration with the triangulation `l` and inner products up to the best value agrees with the best one on the core -/
def Good29 (l : List (Triple 29)) : Prop := ∀ (c : ℝ) (X : Fin 29 → V), IsX c X → SEnd c0 c l (Core X)

theorem IsX.le_chi {c : ℝ} {X : Fin 29 → V} (H : IsX c X) : c ≤ 780281415948817 / 10 ^ 15 := by exact_mod_cast H.hi

/-- a triangulation that is excluded -/
theorem good_of_out {l : List (Triple 29)} (h : SOut c0 l) : Good29 l := fun _ _ H => h.toEnd (c_le_c0 H.le_chi)

/-- another numbering, or the mirror image -/
theorem Good29.same {l t : List (Triple 29)} (h : Good29 t) (e : Same l t) : Good29 l := fun c X H Y T R g σ s r m S => by
  obtain ⟨σ', S' | S'⟩ := e T σ S
  · exact h c X H Y T R g σ' s r m S'
  · exact h c X H Y T.flip _ _ σ' s r.flip (m.flip r) S'

/-- from a tree of boxes that ends in the box `R`, and the neighbourhood of the reference for this box -/
theorem good_of_leaf {t : List (Triple 29)} {B R : ℕ} (root : rootOK 29 B = true) (into0 : Into c0 t B [R])
    (near : ∀ (c : ℝ) (X : Fin 29 → V), IsX c X → ∀ (Y : Fin 29 → V) (σ : Equiv.Perm (Fin 29)), Sep c Y → Rz c0 t R Y σ → ∃ τ : Equiv.Perm (Fin 29), Near edges faces prod (1303 / 1000000) (Y ∘ τ)) : Good29 t :=
  fun c X H Y T Q g σ s r m S => by
  have cc := c_le_c0 H.le_chi
  obtain ⟨σ', k⟩ := (Same.refl t).start c0_lt_one root (s.mono cc) r m S
  obtain ⟨B', hB, σ'', k⟩ := into0 Y σ' (s.mono cc) k
  rw [List.mem_singleton.mp hB] at k
  obtain ⟨τ, n⟩ := near c X H Y σ'' s k
  obtain ⟨A, e⟩ := local_unique c X H _ (s.comp τ) n
  exact ⟨A, τ, e⟩

theorem tammes29_of_good {left : List (List (Triple 29))} (none : SNone 30 c0) (search : SSearch c0 (faces :: left)) (good : ∀ l ∈ left, Good29 l)
    (near : ∀ c : ℝ, c ≤ 780281415948817 / 10 ^ 15 → SNear c0 c edges faces prod (1303 / 1000000)) : Tammes29 := by
  refine tammes29_of_unique fun c X h Y hY => ?_
  refine end_of_cases (G := Core X) none (exists_hull.hull c0_nonneg c0_lt_one) search (fun M hM => ?_) (c_le_c0 h.le_chi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (near c h.le_chi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        obtain ⟨R, e⟩ := local_unique c X h Y s n
        exact ⟨R, Equiv.refl _, e⟩) fun Y τ ⟨R, σ, e⟩ => ⟨R, σ.trans τ, e⟩
  · exact good M hM c X h

/-- **`tammes29_rest` with `Good29` in the place of `SOut c0`** -/
theorem tammes29_good {L L8 L9 L88 L3 : List (List (Triple 29))} (none : SNone 30 c0)
    (search : SSearchD c0 4 7 (faces :: L)) (search8 : SSearch8 c0 L8) (search9 : SSearchP c0 OneNine L9) (search88 : SSearchP c0 TwoEight L88)
    (search3 : SSearchP c0 (OneThree openTriples) L3) (near : ∀ c : ℝ, c ≤ 780281415948817 / 10 ^ 15 → SNear c0 c edges faces prod (1303 / 1000000)) (out : ∀ l ∈ L, Good29 l)
    (out8 : ∀ l ∈ L8, Good29 l) (out9 : ∀ l ∈ L9, Good29 l) (out88 : ∀ l ∈ L88, Good29 l) (out3 : ∀ l ∈ L3, Good29 l) : Tammes29 :=
  tammes29_of_good (left := L ++ (L8 ++ (L9 ++ (L88 ++ L3)))) none (five_searches search search8 search9 search88 search3 cases29) (fun l hl => by
    rcases List.mem_append.mp hl with h | h
    · exact out l h
    rcases List.mem_append.mp h with h | h
    · exact out8 l h
    rcases List.mem_append.mp h with h | h
    · exact out9 l h
    rcases List.mem_append.mp h with h | h
    · exact out88 l h
    · exact out3 l h) near

end N29
#print axioms N29.tammes29_good
#print axioms N29.good_of_leaf
