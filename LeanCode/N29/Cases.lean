import N29.Link444
import N29.Link555f
import N29.Link559f
import N29.Link568f
import N29.Link679f
import N29.Link699f
import N29.Marks
import N29.Two38_0
import N29.Two39_0
import N29.Two89_0
import N29.Two89_1
import N29.Triplek33_1
import N29.Triplek33_2
import N29.Triple888_0
import N29.Triple888_1
import N29.Triple888_2
import N29.Triple888_3
import Tammes.DegOpen
import Tammes.MainExc

/-! # 29 points: the degrees, five cases

`cases`: all degrees are between 4 and 7; or one vertex has degree 8; or one has degree 9; or two have degree 8 (the others always between 4 and 7); or one vertex has degree 3, its
neighbours have the degrees 668, 677, 678, 688, 777 or 778, and all other degrees are between 4 and 7. Without a vertex of degree 3 every 3-cycle of edges is a tile; with one there is
one more 3-cycle, its link. The certificates are due to worker X4 (cert/work/x4/n29/README.md, 18 inputs, 7,268 tiles). (worker B, after N31/Cases.lean of worker D) -/

namespace N29
open Tammes Hull27
variable {T : Atlas 29} {Y : Fin 29 → V} {R g : Fin 29 → Fin 29 → ℝ}

def links : List (LinkData × List (ℕ × ℕ × ℕ)) := [(link555f, words555f), (link559f, words559f), (link568f, words568f), (link679f, words679f), (link699f, words699f)]
theorem links_rows : ∀ d ∈ links, ∀ r ∈ d.1.rows, Holds c0 r := by
  simp only [links, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨link555f_rows, link559f_rows, link568f_rows, link679f_rows, link699f_rows⟩
theorem links_num : ∀ d ∈ links, d.1.Pre ∧ d.1.lo = 4 ∧ d.1.hi = 9 ∧ ∀ k ∈ d.2, d.1.Num 29 (LinkData.kf k.1 k.2.1 k.2.2) := by
  simp only [links, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨link555f_num, link559f_num, link568f_num, link679f_num, link699f_num⟩
def openTriples : List (ℕ × ℕ × ℕ) := [(6, 6, 8), (6, 7, 7), (6, 7, 8), (6, 8, 8), (7, 7, 7), (7, 7, 8)]
def triples3 : List (List (ℕ × ℕ × ℕ)) := [words555f, words559f, words568f, words679f, words699f]
theorem cov5b : ((List.range 10).all fun a => (List.range 10).all fun b => (List.range 10).all fun c => (decide (a < 5) || decide (b < a) || decide (c < b)) || openTriples.elem (a, b, c) ||
    triples3.any fun d => d.elem (a, b, c)) = true := by decide +kernel
theorem cov5 (a : ℕ) (a1 : a ≤ 9) (a2 : 5 ≤ a) (b : ℕ) (b1 : b ≤ 9) (b2 : a ≤ b) (c : ℕ) (c1 : c ≤ 9) (c2 : b ≤ c) : (a, b, c) ∈ openTriples ∨ ∃ d ∈ links, (a, b, c) ∈ d.2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cov5b a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.elem_eq_mem] at h
  rcases h with (h | h) | ⟨w, hw, h⟩
  · omega
  · exact Or.inl h
  · refine Or.inr ?_
    have e : triples3 = links.map Prod.snd := rfl
    rw [e] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact ⟨x, hx, h⟩
theorem cov4b : ((List.range 10).all fun b => (List.range 10).all fun c => (decide (b < 4) || decide (c < b)) || words444.elem (4, b, c)) = true := by decide +kernel
theorem cov4 (b : ℕ) (b1 : b ≤ 9) (b2 : 4 ≤ b) (c : ℕ) (c1 : c ≤ 9) (c2 : b ≤ c) : (4, b, c) ∈ words444 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp cov4b b (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.elem_eq_mem] at h
  rcases h with h | h
  · omega
  · exact h

theorem le_nine (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 29) : (T.nbr v).card ≤ 9 := Nat.lt_succ_iff.mp (lt_high H s v)

theorem k33_num : ∀ k ≤ 9, 4 ≤ k → (triplek33_1.hub k).Num 29 ∧ (triplek33_2.hub k).Num 29 := by decide +kernel
theorem one_three (H : IsHull T c0 Y R g) (s : Sep c0 Y) (a b : Fin 29) (ha : (T.nbr a).card = 3) (hb : (T.nbr b).card = 3) : a = b :=
  ThreeData.one_three triplek33_1 triplek33_2 c0_lt_one (by norm_num) triplek33_1_rows triplek33_2_rows k33_num (by decide +kernel) (by decide +kernel) H s (le_nine H s) a b ha hb

/-- one vertex `Z` of degree 3 -/
theorem three (H : IsHull T c0 Y R g) (s : Sep c0 Y) {Z : Fin 29} (h3 : (T.nbr Z).card = 3) : ∃ A B C, Three openTriples T Z A B C := by
  classical
  have r := H.reg
  have le := le_nine H s
  have rZ := TwoData.rim_of_three H (by norm_num) h3
  obtain ⟨A, B, C, ab, ac, bc, hn, mem, ge, -, tile, rim⟩ := LinkData.open_three c0_lt_one (by norm_num) [(link444, words444)] links openTriples
    (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using link444_rows)
    (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using link444_num)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl)
    (fun b b1 b2 c c1 c2 => ⟨_, List.mem_singleton.mpr rfl, cov4 b b1 b2 c c1 c2⟩) links_rows links_num
    (fun a a1 a2 b b1 b2 c c1 c2 => cov5 a a1 a2 b b1 b2 c c1 c2) cliqueTiles cliqueNum H s le h3 (fun v h => one_three H s v Z h h3) (fun v _ => le v) fun _ _ => le
  refine ⟨A, B, C, h3, hn, ⟨ab, ac, bc⟩, mem, fun v hv => ?_, tile⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  have nv : ¬ T.edge Z v := fun e => by
    have := Atlas.mem_nbr.mpr e
    rw [hn] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact hv.2.1 h
    · exact hv.2.2.1 h
    · exact hv.2.2.2 h
  have h9 : (T.nbr v).card ≠ 9 := fun h9 =>
    TwoData.two_centres two39_0 c0_lt_one two39_0_rows two39_0_num H s (Ne.symm hv.1) h3 h9 ⟨fun e => absurd e nv, fun h => absurd h (by decide)⟩ (fun _ => rZ) (fun _ => rim v hv.1 nv)
      fun w wz _ => ⟨ge w wz, le w⟩
  have h8 : (T.nbr v).card ≠ 8 := fun h8 =>
    TwoData.two_centres two38_0 c0_lt_one two38_0_rows two38_0_num H s (Ne.symm hv.1) h3 h8 ⟨fun e => absurd e nv, fun h => absurd h (by decide)⟩ (fun _ => rZ) (fun _ => rim v hv.1 nv)
      fun w wz _ => ⟨ge w wz, le w⟩
  refine ⟨ge v hv.1, ?_⟩
  have := le v
  omega

def triples888 : List ThreeData := [triple888_0, triple888_1, triple888_2, triple888_3]
theorem triples888_rows : ∀ D ∈ triples888, ∀ r ∈ D.rows, Holds c0 r := by
  simp only [triples888, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨triple888_0_rows, triple888_1_rows, triple888_2_rows, triple888_3_rows⟩
theorem triples888_num : ∀ D ∈ triples888, D.Num 29 := by
  simp only [triples888, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨triple888_0_num, triple888_1_num, triple888_2_num, triple888_3_num⟩
theorem triples888_form : (∀ D ∈ triples888, D.K 0 = 8 ∧ D.K 1 = 8 ∧ D.K 2 = 8 ∧ D.lo = 4 ∧ D.hi = 8) ∧ ∀ e ≤ 3, ∃ D ∈ triples888, D.e = e := by decide +kernel

/-- **The five cases** -/
theorem cases (H : IsHull T c0 Y R g) (s : Sep c0 Y) : (Clique T ∧ (Others T ∅ ∨ (∃ a, (T.nbr a).card = 8 ∧ Others T {a}) ∨ (∃ a, (T.nbr a).card = 9 ∧ Others T {a}) ∨
      ∃ a b, a ≠ b ∧ (T.nbr a).card = 8 ∧ (T.nbr b).card = 8 ∧ Others T {a, b})) ∨ OneThree openTriples T := by
  classical
  by_cases h3 : ∃ Z, (T.nbr Z).card = 3
  · obtain ⟨Z, h⟩ := h3
    exact Or.inr ⟨Z, three H s h⟩
  have ge : ∀ v, 4 ≤ (T.nbr v).card := fun v => by
    have := H.reg.degree v
    have : (T.nbr v).card ≠ 3 := fun h => h3 ⟨v, h⟩
    omega
  have le := le_nine H s
  have cl := H.cliqueP s ge cliqueTiles cliqueNum
  have rim := TwoData.rim_of_clique H.reg cl ge
  have no89 {a b : Fin 29} (h8 : (T.nbr a).card = 8) (h9 : (T.nbr b).card = 9) : False := by
    have ab : a ≠ b := fun h => by rw [h] at h8; omega
    by_cases e : T.edge a b
    · exact TwoData.two_centres two89_1 c0_lt_one two89_1_rows two89_1_num H s ab h8 h9 ⟨fun _ => rfl, fun _ => e⟩ (fun _ => rim a) (fun _ => rim b) fun w _ _ => ⟨ge w, le w⟩
    · exact TwoData.two_centres two89_0 c0_lt_one two89_0_rows two89_0_num H s ab h8 h9 ⟨fun h => absurd h e, fun h => absurd h (by decide)⟩ (fun _ => rim a) (fun _ => rim b)
        fun w _ _ => ⟨ge w, le w⟩
  refine Or.inl ⟨cl, ?_⟩
  by_cases h9 : ∃ a, (T.nbr a).card = 9
  · obtain ⟨a, ha⟩ := h9
    refine Or.inr (Or.inr (Or.inl ⟨a, ha, fun v hv => ⟨ge v, ?_⟩⟩))
    rw [Finset.mem_singleton] at hv
    have h1 : (T.nbr v).card ≠ 9 := fun h => hv (no99 H s (fun v => ⟨ge v, le v⟩) h ha)
    have h2 : (T.nbr v).card ≠ 8 := fun h => no89 h ha
    have := le v
    omega
  have le8 : ∀ v, (T.nbr v).card ≤ 8 := fun v => by
    have := le v
    have : (T.nbr v).card ≠ 9 := fun h => h9 ⟨v, h⟩
    omega
  by_cases h8 : ∃ a, (T.nbr a).card = 8
  · obtain ⟨a, ha⟩ := h8
    by_cases h8' : ∃ b, a ≠ b ∧ (T.nbr b).card = 8
    · obtain ⟨b, ab, hb⟩ := h8'
      refine Or.inr (Or.inr (Or.inr ⟨a, b, ab, ha, hb, fun v hv => ⟨ge v, ?_⟩⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have h1 : (T.nbr v).card ≠ 8 := fun h =>
        ThreeData.no_three c0_lt_one triples888 triples888_rows triples888_num triples888_form.1 triples888_form.2 H s rim (fun v => ⟨ge v, le8 v⟩) ab (Ne.symm hv.1) (Ne.symm hv.2) ha hb h
      have := le8 v
      omega
    · refine Or.inr (Or.inl ⟨a, ha, fun v hv => ⟨ge v, ?_⟩⟩)
      rw [Finset.mem_singleton] at hv
      have h1 : (T.nbr v).card ≠ 8 := fun h => h8' ⟨v, Ne.symm hv, h⟩
      have := le8 v
      omega
  · refine Or.inl fun v _ => ⟨ge v, ?_⟩
    have h1 : (T.nbr v).card ≠ 8 := fun h => h8 ⟨v, h⟩
    have := le8 v
    omega

end N29
#print axioms N29.cases
