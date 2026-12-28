import N29.Gate88
import N29.Gate9
import N29.GateA
import N29.Oct.Search
import Tammes.StarExc
import Tammes.MainExc
import Tammes.ThreeWords

/-! # 29 points: one vertex of degree 9, or two vertices of degree 8 (worker E, after N31/Exc.lean of worker D)

The word around the vertex of degree 9 or 8 is one of the lists of N29/Gate9.lean, GateA.lean, Gate88.lean; the search that starts with this word (N29/Oct/Search.lean) finds the maps of
`N29.Oct.left`. -/

noncomputable section
namespace N29
open Tammes Hull27

def quad (l : List ℕ) : List ℕ := [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0]
/-- the two lists are equal -/
def eqW : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | a :: x, b :: y => ThreeW.eqN a b && eqW x y
  | _, _ => false
theorem eqW_ok : ∀ {x y : List (List ℕ)}, eqW x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqW] at h
  | _ :: _, [], h => by simp [eqW] at h
  | a :: x, b :: y, h => by
    rw [eqW, Bool.and_eq_true] at h
    rw [ThreeW.eqN_ok h.1, eqW_ok h.2]
/-- every list of words that is not empty is one of the lists of the search; `t`: the number of other vertices of degree 8 -/
def covW (P R : List (List ℕ × List (List ℕ))) (t : ℕ) : Bool := P.all fun p => ThreeW.eqN p.1 (quad p.1) && (p.2.isEmpty || R.any fun q => ThreeW.eqN q.1 (quad p.1 ++ [t]) && eqW p.2 q.2)
theorem covW_ok {P R : List (List ℕ × List (List ℕ))} {t : ℕ} (h : covW P R t = true) {n x : List ℕ} {W : List (List ℕ)} (m : (n, W) ∈ P) (hx : x ∈ W) :
    n = quad n ∧ ∃ q ∈ R, q.1 = quad n ++ [t] ∧ x ∈ q.2 := by
  have k := List.all_eq_true.mp h _ m
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at k
  refine ⟨ThreeW.eqN_ok k.1, ?_⟩
  rcases k.2 with e | e
  · rw [e] at hx; exact absurd hx List.not_mem_nil
  · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp e
    rw [Bool.and_eq_true] at e
    exact ⟨q, hq, ThreeW.eqN_ok e.1, eqW_ok e.2 ▸ hx⟩
theorem sub9 : covW roots9 Oct.roots9 0 = true := by decide +kernel
theorem subA : covW rootsA Oct.roots8 1 = true := by decide +kernel
theorem sub88 : covW roots88 Oct.roots8 1 = true := by decide +kernel

theorem search9 : SSearchP c0 OneNine Oct.left := fun Y T R g s H p => by
  obtain ⟨cl, h, h9, o⟩ := p
  have o' : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v ne => o v (by simpa using ne)
  obtain ⟨n, W, m, cn, u, e, x, hx, w⟩ := words9 H s cl h9 o'
  obtain ⟨q0, q, hq, q1, q2⟩ := covW_ok sub9 m hx
  rw [show n = quad n from q0] at cn
  exact Oct.search9 Y T R g s H cl h9 (fun v ne => ⟨(o' v ne).1, (o' v ne).2.trans (by norm_num)⟩) (n := q.1) (W := q.2) hq
    (by rw [q1]; exact counts_nine (by omega) (fun v ne => (o' v ne).2) cn) ⟨u, e, x, q2, w⟩

theorem search88 : SSearchP c0 TwoEight Oct.left := fun Y T R g s H p => by
  obtain ⟨cl, h, z, hz, h8, z8, o⟩ := p
  have o' : ∀ v, v ≠ h → v ≠ z → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v a b => o v (by simp [a, b])
  have o8 : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := fun v ne => by
    by_cases q : v = z
    · rw [q, z8]; norm_num
    · exact ⟨(o' v ne q).1, (o' v ne q).2.trans (by norm_num)⟩
  have key : ∃ (n x : List ℕ), (∃ q ∈ Oct.roots8, q.1 = quad n ++ [1] ∧ x ∈ q.2) ∧ Wide.Counts T (quad n) ∧ ∃ u, T.edge h u ∧ T.word h u ∈ Wide.imgs x := by
    by_cases e : T.edge h z
    · obtain ⟨n, W, m, cn, u, e, x, hx, w⟩ := wordsA H s cl h8 z8 e o'
      obtain ⟨q0, q⟩ := covW_ok subA m hx
      rw [show n = quad n from q0] at cn
      exact ⟨n, x, q, cn, u, e, w⟩
    · obtain ⟨n, W, m, cn, u, e, x, hx, w⟩ := words88 H s cl h8 z8 hz.symm e o'
      obtain ⟨q0, q⟩ := covW_ok sub88 m hx
      rw [show n = quad n from q0] at cn
      exact ⟨n, x, q, cn, u, e, w⟩
  obtain ⟨n, x, ⟨q, hq, q1, q2⟩, cn, u, e, w⟩ := key
  exact Oct.search8 Y T R g s H cl h8 o8 (n := q.1) (W := q.2) hq
    (by rw [q1]; exact counts_two h8.ge z8 hz.symm (fun v a b => (o' v a b).2) cn) ⟨u, e, x, q2, w⟩

end N29
end
#print axioms N29.search9
#print axioms N29.search88
