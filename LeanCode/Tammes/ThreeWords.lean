import Tammes.StarThreeGate
import Tammes.MainExc

/-! # The words around a neighbour of the vertex of degree 3, without prices (worker E)

`three_words`: the neighbours of `A`, read from the vertex `Z` of degree 3 on, are `Z`, `B`, `A - 3` vertices of degree 4 to 7, `C` (or this word backwards). `okT` compares all words that are possible by
Euler's formula with a list of numbers and words. -/

noncomputable section
namespace Tammes.ThreeW
open Finset Hull27 Hull27.Atlas
open scoped Classical

/-- all words of length `n` with the letters 4 to 7 -/
def gen : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => [4, 5, 6, 7].flatMap fun a => (gen n).map (a :: ·)
theorem mem_gen : ∀ {x : List ℕ}, (∀ a ∈ x, 4 ≤ a ∧ a ≤ 7) → x ∈ gen x.length
  | [], _ => List.mem_singleton.mpr rfl
  | a :: x, h => by
    obtain ⟨h1, h2⟩ := h a (by simp)
    refine List.mem_flatMap.mpr ⟨a, ?_, List.mem_map.mpr ⟨x, mem_gen fun b hb => h b (List.mem_cons_of_mem _ hb), rfl⟩⟩
    have : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp

def enc (x : List ℕ) : ℕ := x.foldl (fun a b => 8 * a + b) 0
/-- of a word and the word backwards one is enough -/
def keep (x : List ℕ) : Bool := Nat.ble (enc x) (enc x.reverse)
theorem keep_or (x : List ℕ) : keep x = true ∨ keep x.reverse = true := by
  unfold keep; rw [List.reverse_reverse, Nat.ble_eq, Nat.ble_eq]; exact Nat.le_total _ _
/-- the letters are not more than there are vertices -/
def fits (x q : List ℕ) : Bool := Nat.ble (x.count 4) (q.getD 0 0) && Nat.ble (x.count 5) (q.getD 1 0) && Nat.ble (x.count 6) (q.getD 2 0) && Nat.ble (x.count 7) (q.getD 3 0)
def cand (A B C : ℕ) (q : List ℕ) : List (List ℕ) := ((gen (A - 3)).filter fun x => (!Nat.beq B C || keep x) && fits x q).map fun x => 3 :: B :: (x ++ [C])
/-- the numbers of all vertices of degree 4 to 8 -/
def nums (A B C : ℕ) (q : List ℕ) : List ℕ := (List.range 5).map fun j => q.getD j 0 + ((if A = j + 4 then 1 else 0) + (if B = j + 4 then 1 else 0) + if C = j + 4 then 1 else 0)
def eqN : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: x, b :: y => Nat.beq a b && eqN x y
  | _, _ => false
theorem eqN_ok : ∀ {x y : List ℕ}, eqN x y = true → x = y
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
    simp only [eqN, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqN_ok h.2]
  | [], _ :: _, h => by simp [eqN] at h
  | _ :: _, [], h => by simp [eqN] at h
/-- the first list is a part of the second, in the same order -/
def subL (X : List (List ℕ)) : List (List ℕ) → Bool
  | [] => X.isEmpty
  | y :: Y => match X with
    | [] => true
    | x :: X' => if eqN x y then subL X' Y else subL (x :: X') Y
theorem subL_ok : ∀ {Y X : List (List ℕ)}, subL X Y = true → ∀ x ∈ X, x ∈ Y
  | [], X, h, x, hx => by
    simp only [subL, List.isEmpty_iff] at h; rw [h] at hx; exact absurd hx List.not_mem_nil
  | y :: Y, [], _, x, hx => absurd hx List.not_mem_nil
  | y :: Y, z :: X, h, x, hx => by
    simp only [subL] at h
    split_ifs at h with e
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [eqN_ok e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (subL_ok h x hx)
    · exact List.mem_cons_of_mem _ (subL_ok h x hx)
def find (n : List ℕ) : List (List ℕ × List (List ℕ)) → List (List ℕ)
  | [] => []
  | p :: L => if eqN p.1 n then p.2 else find n L
theorem find_ok {n x : List ℕ} : ∀ {L : List (List ℕ × List (List ℕ))}, x ∈ find n L → ∃ p ∈ L, p.1 = n ∧ x ∈ p.2
  | [], h => absurd h List.not_mem_nil
  | p :: L, h => by
    unfold find at h
    split_ifs at h with e
    · exact ⟨p, List.mem_cons_self, eqN_ok e, h⟩
    · obtain ⟨q, hq, k⟩ := find_ok h; exact ⟨q, List.mem_cons_of_mem _ hq, k⟩
/-- all numbers `a`, `b`, `c`, `d` of the other vertices of degree 4 to 7 with sum `m` that Euler's formula leaves -/
def okT (m : ℕ) (L : List (List ℕ × List (List ℕ))) (A B C : ℕ) : Bool := (List.range (m + 1)).all fun a => (List.range (m + 1)).all fun d =>
  !(Nat.beq (2 * a + (A + B + C + d - 9 - 2 * a) + 9) (A + B + C + d) && Nat.beq (a + (A + B + C + d - 9 - 2 * a) + (m - a - (A + B + C + d - 9 - 2 * a) - d) + d) m) ||
    subL (cand A B C [a, A + B + C + d - 9 - 2 * a, m - a - (A + B + C + d - 9 - 2 * a) - d, d]) (find (nums A B C [a, A + B + C + d - 9 - 2 * a, m - a - (A + B + C + d - 9 - 2 * a) - d, d]) L)

theorem img (b c : ℕ) (x : List ℕ) : 3 :: b :: (x ++ [c]) ∈ Wide.imgs (3 :: b :: (x ++ [c])) := (Star.imgs_rev _ (by simp)).2
theorem img_back (b c : ℕ) (x : List ℕ) : 3 :: b :: (x ++ [c]) ∈ Wide.imgs (3 :: c :: (x.reverse ++ [b])) := by
  unfold Wide.imgs
  refine List.mem_flatMap.mpr ⟨x.length + 2, List.mem_range.mpr (by simp), List.mem_cons_of_mem _ (List.mem_singleton.mpr ?_)⟩
  have e : (3 :: c :: (x.reverse ++ [b])).reverse = (b :: (x ++ [c])) ++ [3] := by simp
  have l : (b :: (x ++ [c])).length = x.length + 2 := by simp
  unfold Wide.turned
  rw [e, List.drop_left' l, List.take_left' l]; rfl

variable {nv : ℕ} {T : Atlas nv} {op : List (ℕ × ℕ × ℕ)} {Z A B C : Fin nv}
theorem words (r : T.Regular) (t : Three op T Z A B C) (h4 : 4 ≤ (T.nbr A).card) : ∃ x : List ℕ, x.length = (T.nbr A).card - 3 ∧ (∀ a ∈ x, 4 ≤ a ∧ a ≤ 7) ∧
    (∀ j, x.count j ≤ ((({Z, A, B, C} : Finset (Fin nv))ᶜ).filter fun v => (T.nbr v).card = j).card) ∧ T.word A Z ∈ Wide.imgs (3 :: (T.nbr B).card :: (x ++ [(T.nbr C).card])) ∧
    ((T.nbr B).card = (T.nbr C).card → T.word A Z ∈ Wide.imgs (3 :: (T.nbr B).card :: (x.reverse ++ [(T.nbr C).card]))) := by
  obtain ⟨AB, AC, BC⟩ := t.ne
  have nb (v) : T.edge Z v ↔ v = A ∨ v = B ∨ v = C := by rw [← mem_nbr, t.nbr]; simp
  have ZA : T.edge Z A := (nb A).mpr (.inl rfl)
  have e : T.edge A Z := r.rev ZA
  obtain ⟨k, hk⟩ : ∃ k, (T.nbr A).card = k + 3 := ⟨(T.nbr A).card - 3, by omega⟩
  have inj {i j : ℕ} (hi : i < k + 3) (hj : j < k + 3) (h : T.ringAt A Z i = T.ringAt A Z j) : i = j :=
    ringAt_injOn r e (by rw [hk]; exact Finset.mem_coe.mpr (mem_range.mpr hi)) (by rw [hk]; exact Finset.mem_coe.mpr (mem_range.mpr hj)) h
  have nA (i) : T.ringAt A Z i ≠ A := (r.ne (ringAt_edge r e i)).symm
  have p1 : T.ringAt A Z 1 = B ∨ T.ringAt A Z 1 = C := by
    have := (r.corner ZA).c.edge
    exact ((nb _).mp (r.rev this)).resolve_left (nA 1)
  have pl : T.ringAt A Z (k + 2) = B ∨ T.ringAt A Z (k + 2) = C := by
    have a := r.corner (r.rev (ringAt_edge r e (k + 2)))
    rw [← ringAt_succ, show k + 2 + 1 = 0 + (T.nbr A).card by omega, ringAt_add_card r e, ringAt_zero] at a
    exact ((nb _).mp a.c.edge).resolve_left (nA _)
  have ne : T.ringAt A Z 1 ≠ T.ringAt A Z (k + 2) := fun h => by have := inj (by omega) (by omega) h; omega
  set L : List (Fin nv) := (List.range k).map fun i => T.ringAt A Z (i + 2) with hL
  have out : ∀ v ∈ L, v ∈ (({Z, A, B, C} : Finset (Fin nv))ᶜ) := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hi := List.mem_range.mp hi
    have n0 : T.ringAt A Z (i + 2) ≠ Z := fun h => by have := inj (j := 0) (by omega) (by omega) h; omega
    have n1 : T.ringAt A Z (i + 2) ≠ T.ringAt A Z 1 := fun h => by have := inj (by omega) (by omega) h; omega
    have n2 : T.ringAt A Z (i + 2) ≠ T.ringAt A Z (k + 2) := fun h => by have := inj (by omega) (by omega) h; omega
    simp only [mem_compl, mem_insert, mem_singleton, not_or]
    refine ⟨n0, nA _, fun h => ?_, fun h => ?_⟩
    · rcases p1 with p | p
      · exact n1 (h.trans p.symm)
      · rcases pl with q | q
        · exact n2 (h.trans q.symm)
        · exact ne (p.trans q.symm)
    · rcases p1 with p | p
      · rcases pl with q | q
        · exact ne (p.trans q.symm)
        · exact n2 (h.trans q.symm)
      · exact n1 (h.trans p.symm)
  have nd : L.Nodup := List.nodup_range.map_on fun i hi j hj h => by
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have := inj (by omega) (by omega) h; omega
  have w : T.word A Z = 3 :: (T.nbr (T.ringAt A Z 1)).card :: (L.map (fun v => (T.nbr v).card) ++ [(T.nbr (T.ringAt A Z (k + 2))).card]) := by
    unfold word
    rw [hk, List.range_succ, List.map_append, List.range_succ_eq_map, List.range_succ_eq_map, hL]
    simp only [List.map_cons, List.map_map, List.map_nil, List.cons_append, ringAt_zero, t.deg]
    rfl
  have cn (j) : (L.map fun v => (T.nbr v).card).count j ≤ ((({Z, A, B, C} : Finset (Fin nv))ᶜ).filter fun v => (T.nbr v).card = j).card := by
    rw [List.count, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
    refine card_le_card fun v hv => ?_
    obtain ⟨a, b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
    exact mem_filter.mpr ⟨out v a, by simpa using b⟩
  have lt : ∀ a ∈ L.map (fun v => (T.nbr v).card), 4 ≤ a ∧ a ≤ 7 := fun a ha => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact t.others v (mem_compl.mp (out v hv))
  have ln : (L.map fun v => (T.nbr v).card).length = (T.nbr A).card - 3 := by simp [hL, hk]
  generalize L.map (fun v => (T.nbr v).card) = x at w cn lt ln
  rcases p1 with p | p <;> rcases pl with q | q
  · exact absurd (p.trans q.symm) ne
  · rw [p, q] at w
    refine ⟨x, ln, lt, cn, by rw [w]; exact img _ _ _, fun h => ?_⟩
    rw [w, h]; exact img_back _ _ _
  · rw [p, q] at w
    refine ⟨x.reverse, by rw [List.length_reverse, ln], fun a ha => lt a (List.mem_reverse.mp ha), fun j => by rw [List.count_reverse]; exact cn j, by rw [w]; exact img_back _ _ _, fun h => ?_⟩
    rw [w, h, List.reverse_reverse]; exact img _ _ _
  · exact absurd (p.trans q.symm) ne

theorem split (r : T.Regular) (t : Three op T Z A B C) (F : Fin nv → ℕ) : ∑ v, F v = F Z + (F A + (F B + F C)) + ∑ v ∈ (({Z, A, B, C} : Finset (Fin nv))ᶜ), F v := by
  obtain ⟨AB, AC, BC⟩ := t.ne
  have nb (v) (h : v = A ∨ v = B ∨ v = C) : Z ≠ v := r.ne (by rw [← mem_nbr, t.nbr]; simpa using h)
  rw [← sum_add_sum_compl ({Z, A, B, C} : Finset (Fin nv)) F]
  congr 1
  rw [sum_insert, sum_insert, sum_insert, sum_singleton]
  · simpa using BC
  · simpa using ⟨AB, AC⟩
  · simpa using ⟨nb A (.inl rfl), nb B (.inr (.inl rfl)), nb C (.inr (.inr rfl))⟩

/-- **The word around `A` from `Z` on is in the list** -/
theorem three_words {m : ℕ} {L : List (List ℕ × List (List ℕ))} (r : T.Regular) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (e : nv = m + 4) (t : Three op T Z A B C) (h4 : 4 ≤ (T.nbr A).card)
    (ok : okT m L (T.nbr A).card (T.nbr B).card (T.nbr C).card = true) : ∃ p ∈ L, (∀ k, 4 ≤ k → k ≤ 8 → (univ.filter fun v => (T.nbr v).card = k).card = p.1.getD (k - 4) 0) ∧
    ∃ x ∈ p.2, T.word A Z ∈ Wide.imgs x := by
  obtain ⟨x, xl, x4, xc, w1, w2⟩ := words r t h4
  set S : Finset (Fin nv) := ({Z, A, B, C} : Finset (Fin nv))ᶜ with hS
  have fb (f : ℕ → ℕ) : ∑ v ∈ S, f (T.nbr v).card = ∑ j ∈ Icc 4 7, (S.filter fun v => (T.nbr v).card = j).card * f j := by
    rw [← sum_fiberwise_of_maps_to (s := S) (t := Icc 4 7) (g := fun v => (T.nbr v).card) (fun v hv => mem_Icc.mpr (t.others v (mem_compl.mp hv))) fun v => f (T.nbr v).card]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (g := fun _ => f j) fun v hv => by rw [(mem_filter.mp hv).2], sum_const, smul_eq_mul]
  have four (g : ℕ → ℕ) : ∑ j ∈ Icc 4 7, g j = g 4 + (g 5 + (g 6 + g 7)) := by
    rw [show Icc 4 7 = {4, 5, 6, 7} from rfl]; simp
  have s0 := split r t fun _ => 1
  have s1 := split r t fun v => (T.nbr v).card
  have f0 := fb fun _ => 1
  have f1 := fb fun k => k
  rw [← hS] at s0 s1
  rw [four] at f0 f1
  rw [f0] at s0
  rw [f1, t.deg] at s1
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at s0
  have sk (k : ℕ) (k4 : 4 ≤ k) : (univ.filter fun v => (T.nbr v).card = k).card = (S.filter fun v => (T.nbr v).card = k).card +
      ((if (T.nbr A).card = k then 1 else 0) + ((if (T.nbr B).card = k then 1 else 0) + if (T.nbr C).card = k then 1 else 0)) := by
    have := split r t fun v => if (T.nbr v).card = k then 1 else 0
    rw [← card_filter, ← hS, ← card_filter, t.deg, if_neg (by omega : ¬ 3 = k)] at this
    omega
  have k8 : (S.filter fun v => (T.nbr v).card = 8).card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv => by have := t.others v (mem_compl.mp hv); omega)
  clear_value S
  generalize (T.nbr A).card = a at *
  generalize (T.nbr B).card = b at *
  generalize (T.nbr C).card = c at *
  set q0 := (S.filter fun v => (T.nbr v).card = 4).card with h0
  set q1 := (S.filter fun v => (T.nbr v).card = 5).card with h1
  set q2 := (S.filter fun v => (T.nbr v).card = 6).card with h2
  set q3 := (S.filter fun v => (T.nbr v).card = 7).card with h3
  have e1 : a + b + c + q3 - 9 - 2 * q0 = q1 := by omega
  have e2 : m - q0 - q1 - q3 = q2 := by omega
  have k := List.all_eq_true.mp (List.all_eq_true.mp ok q0 (List.mem_range.mpr (by omega))) q3 (List.mem_range.mpr (by omega))
  rw [e1, e2] at k
  rw [show 2 * q0 + q1 + 9 = a + b + c + q3 by omega, show q0 + q1 + q2 + q3 = m by omega, Nat.beq_refl, Nat.beq_refl] at k
  replace k : subL (cand a b c [q0, q1, q2, q3]) (find (nums a b c [q0, q1, q2, q3]) L) = true := by simpa using k
  have fin (y : List ℕ) (yl : y.length = a - 3) (y4 : ∀ u ∈ y, 4 ≤ u ∧ u ≤ 7) (yc : ∀ j, y.count j ≤ (S.filter fun v => (T.nbr v).card = j).card) (hk : (!Nat.beq b c || keep y) = true)
      (w : T.word A Z ∈ Wide.imgs (3 :: b :: (y ++ [c]))) : ∃ p ∈ L, (∀ k, 4 ≤ k → k ≤ 8 → (univ.filter fun v => (T.nbr v).card = k).card = p.1.getD (k - 4) 0) ∧
      ∃ x ∈ p.2, T.word A Z ∈ Wide.imgs x := by
    have my : 3 :: b :: (y ++ [c]) ∈ cand a b c [q0, q1, q2, q3] := by
      refine List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨yl ▸ mem_gen y4, ?_⟩, rfl⟩
      rw [hk, Bool.true_and]
      unfold fits
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨⟨yc 4, yc 5⟩, yc 6⟩, yc 7⟩
    obtain ⟨p, hp, pn, px⟩ := find_ok (subL_ok k _ my)
    refine ⟨p, hp, fun k k4 k8' => ?_, _, px, w⟩
    rw [sk k k4, pn]
    unfold nums
    interval_cases k <;> simp [List.range_succ, ← h0, ← h1, ← h2, ← h3, k8] <;> omega
  by_cases bc : b = c
  · rcases keep_or x with h | h
    · exact fin x xl x4 xc (by rw [h, Bool.or_true]) w1
    · exact fin x.reverse (by rw [List.length_reverse, xl]) (fun u hu => x4 u (List.mem_reverse.mp hu)) (fun j => by rw [List.count_reverse]; exact xc j) (by rw [h, Bool.or_true]) (w2 bc)
  · refine fin x xl x4 xc ?_ w1
    have : Nat.beq b c = false := by rw [← Bool.not_eq_true]; exact fun h => bc (Nat.eq_of_beq_eq_true h)
    rw [this]; rfl

end Tammes.ThreeW
end
#print axioms Tammes.ThreeW.three_words
