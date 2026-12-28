import Tammes.HubOut

/-! # Words whose price is above the budget leave the lists of the gates (worker E)

`word_out`: a word that is a turn of the word of an accepted row with a price above the budget does not occur, at a vertex of any degree. `left_words`: the list `ra` of a gate may be replaced by
the shorter list `rb`, if every word that is missing is such a turn (`walk`: the rows with their words; `leftOK`). -/

namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force)
variable {nv : ℕ} {c0 : ℝ} {P : Pm} {T : Atlas nv}

theorem word_out {m : ℕ} {l : List ℕ} (G : StarK.Good c0 m l P.L) (Ba : StarK.base P = true) {r : Rw} (h : RwJ c0 nv P r) {B : ℕ} (h1 : c0 < 1) (e0 : P.e = 0) (hB : bud P nv 0 0 B = true) (n2 : 2 ≤ nv)
    (I : Geo c0 T) (h4 : ∀ v, 4 ≤ (T.nbr v).card) (sB : B < r.s) (r0 : 0 < r.w.length) {x : List ℕ} (t' : Turn (x.map (· - 4)) r.w) {v u : Fin nv} (e : T.edge v u) (w : T.word v u ∈ Wide.imgs x) : False := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have rg := H.sphere.toRegular
  have t : Turn (wd T v (T.turn v u)) (x.map (· - 4)) := by
    have t := (Turn.of_imgs w).low.rev
    rw [word_low rg h4 e, ← List.map_reverse, List.reverse_reverse, List.map_map] at t
    have i : ((· - 4) ∘ (· + 4) : ℕ → ℕ) = id := funext fun x => by simp
    rwa [i, List.map_id] at t
  obtain ⟨u', e', w'⟩ := turn_low rg h4 (rg.rev (rg.corner e).c.edge) (t.trans t') r0
  exact row_out G Ba h h1 e0 hB n2 I h4 sB e' w'

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: x, b :: y => Nat.beq a b && eqL x y
  | _, _ => false
theorem eqL_eq : ∀ {x y : List ℕ}, eqL x y = true → x = y
  | [], [], _ => rfl
  | a :: x, b :: y, h => by
    rw [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq h.2]
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h

/-- `x` is the word `w`, or `w` or its reverse turned so that the letter 4 (degree 8) comes first -/
def isTurn (x w : List ℕ) : Bool := eqL x w || (eqL x (w.rotate (w.idxOf 4)) || eqL x (w.reverse.rotate (w.reverse.idxOf 4)))
theorem isTurn_ok {x w : List ℕ} (h : isTurn x w = true) : Turn x w := by
  unfold isTurn at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with h | h | h
  · exact ⟨0, .inl (by rw [eqL_eq h, List.rotate_zero])⟩
  · exact ⟨_, .inl (eqL_eq h)⟩
  · exact ⟨_, .inr (eqL_eq h)⟩

/-- the words `ls`, a list for each row, are excluded by the rows -/
def walk (B : ℕ) : List Rw → List (List (List ℕ)) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | r :: W, l :: ls => (l.all fun y => Nat.blt B r.s && (Nat.blt 0 r.w.length && isTurn y r.w)) && walk B W ls
theorem walk_ok {B : ℕ} : ∀ {W : List Rw} {ls : List (List (List ℕ))}, walk B W ls = true → ∀ l ∈ ls, ∀ y ∈ l, ∃ r ∈ W, B < r.s ∧ 0 < r.w.length ∧ Turn y r.w
  | _, [], _, l, hl => absurd hl List.not_mem_nil
  | [], _ :: _, h, _, _ => by simp [walk] at h
  | r :: W, l :: ls, h, l', hl => fun y hy => by
    rw [walk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hl with rfl | hl
    · have k := List.all_eq_true.mp h.1 y hy
      rw [Bool.and_eq_true, Bool.and_eq_true] at k
      exact ⟨r, List.mem_cons_self, Nat.le_of_ble_eq_true k.1, Nat.le_of_ble_eq_true k.2.1, isTurn_ok k.2.2⟩
    · obtain ⟨q, hq, k⟩ := walk_ok h.2 l' hl y hy
      exact ⟨q, List.mem_cons_of_mem _ hq, k⟩

/-- a word as a number in base 16 with a first digit 1; a letter above 15 gives 0 -/
def en : List ℕ → ℕ
  | [] => 1
  | a :: x => bif Nat.blt a 16 then (bif Nat.blt 0 (en x) then Nat.add a (Nat.mul 16 (en x)) else 0) else 0
theorem en_inj : ∀ {x y : List ℕ}, en x = en y → 0 < en x → x = y
  | [], [], _, _ => rfl
  | [], b :: y, h, _ => by
    simp only [en] at h
    cases q : Nat.blt b 16 <;> cases k : Nat.blt 0 (en y) <;> rw [q] at h <;> (try rw [k] at h) <;> simp only [cond_true, cond_false, Nat.add_eq, Nat.mul_eq] at h
    all_goals first | omega | (have := Nat.le_of_ble_eq_true k; omega)
  | a :: x, [], h, _ => by
    simp only [en] at h
    cases q : Nat.blt a 16 <;> cases k : Nat.blt 0 (en x) <;> rw [q] at h <;> (try rw [k] at h) <;> simp only [cond_true, cond_false, Nat.add_eq, Nat.mul_eq] at h
    all_goals first | omega | (have := Nat.le_of_ble_eq_true k; omega)
  | a :: x, b :: y, h, h0 => by
    simp only [en] at h h0
    cases q : Nat.blt a 16 <;> cases k : Nat.blt 0 (en x) <;> rw [q] at h h0 <;> (try rw [k] at h h0) <;> simp only [cond_true, cond_false, Nat.add_eq, Nat.mul_eq] at h h0
    all_goals try omega
    cases q' : Nat.blt b 16 <;> cases k' : Nat.blt 0 (en y) <;> rw [q'] at h <;> (try rw [k'] at h) <;> simp only [cond_true, cond_false] at h
    all_goals try omega
    have q := Nat.le_of_ble_eq_true q
    have q' := Nat.le_of_ble_eq_true q'
    have k := Nat.le_of_ble_eq_true k
    have e : a = b := by omega
    have e' : en x = en y := by omega
    rw [e, en_inj e' k]

/-- `M` is `L` without some words `x` with `ex x` -/
def sub (ex : List ℕ → Bool) : List (List ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | x :: L, [] => ex x && sub ex L []
  | x :: L, y :: M => bif eqL x y then sub ex L M else ex x && sub ex L (y :: M)
theorem sub_ok {ex : List ℕ → Bool} : ∀ {L M : List (List ℕ)}, sub ex L M = true → ∀ x ∈ L, x ∈ M ∨ ex x = true
  | [], _, _, _, h => absurd h List.not_mem_nil
  | x :: L, [], h, z, hz => by
    rw [sub, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact .inr h.1
    · exact sub_ok h.2 z hz
  | x :: L, y :: M, h, z, hz => by
    rw [sub] at h
    cases q : eqL x y <;> rw [q] at h
    · rw [cond_false, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inr h.1
      · exact sub_ok h.2 z hz
    · rw [cond_true] at h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inl (by rw [eqL_eq q]; exact List.mem_cons_self)
      · exact (sub_ok h z hz).imp_left (List.mem_cons_of_mem _)
/-- the same for the lists of all classes, in the same order -/
def subs (ex : List ℕ → Bool) : List (List ℕ × List (List ℕ)) → List (List ℕ × List (List ℕ)) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: a, q :: b => eqL q.1 p.1 && (sub ex p.2 q.2 && subs ex a b)
theorem subs_ok {ex : List ℕ → Bool} : ∀ {a b : List (List ℕ × List (List ℕ))}, subs ex a b = true → ∀ p ∈ a, ∀ x ∈ p.2, (∃ M, (p.1, M) ∈ b ∧ x ∈ M) ∨ ex x = true
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [subs] at h
  | p :: a, q :: b, h, z, hz => fun x hx => by
    rw [subs, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · refine (sub_ok h.2.1 x hx).imp_left fun m => ⟨q.2, ?_, m⟩
      rw [← eqL_eq h.1]
      exact List.mem_cons_self
    · exact (subs_ok h.2.2 z hz x hx).imp_left fun ⟨M, m, k⟩ => ⟨M, List.mem_cons_of_mem _ m, k⟩

/-- every word of `ra` is in `rb` under the same class, or its number is in `E` -/
def leftOK (E : List ℕ) (ra rb : List (List ℕ × List (List ℕ))) : Bool := subs (fun x => force (en (x.map (· - 4))) fun c => Nat.blt 0 c && E.any (Nat.beq c)) ra rb

theorem left_words {m : ℕ} {l : List ℕ} (G : StarK.Good c0 m l P.L) (Ba : StarK.base P = true) {W : List (List Rw)} (hW : ∀ l ∈ W, ∀ r ∈ l, RwJ c0 nv P r) {B : ℕ} (h1 : c0 < 1) (e0 : P.e = 0)
    (hB : bud P nv 0 0 B = true) (n2 : 2 ≤ nv) (I : Geo c0 T) (h4 : ∀ v, 4 ≤ (T.nbr v).card) {ra rb : List (List ℕ × List (List ℕ))} {ls : List (List (List ℕ))} (kw : walk B W.flatten ls = true) {E : List ℕ} (kE : eqL E (ls.flatten.map en) = true)
    (k : leftOK E ra rb = true) {h : Fin nv} {C : List ℕ → Prop}
    (a : ∃ n L, (n, L) ∈ ra ∧ C n ∧ ∃ u, T.edge h u ∧ ∃ x ∈ L, T.word h u ∈ Wide.imgs x) : ∃ n L, (n, L) ∈ rb ∧ C n ∧ ∃ u, T.edge h u ∧ ∃ x ∈ L, T.word h u ∈ Wide.imgs x := by
  obtain ⟨n, L, hn, c, u, e, x, hx, w⟩ := a
  rcases subs_ok k _ hn x hx with ⟨M, m, k⟩ | k
  · exact ⟨n, M, m, c, u, e, x, k, w⟩
  · change (Nat.blt 0 _ && E.any (Nat.beq _)) = true at k
    rw [Bool.and_eq_true] at k
    obtain ⟨c, hc, k2⟩ := List.any_eq_true.mp k.2
    rw [eqL_eq kE] at hc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l', hl, hy⟩ := List.mem_flatten.mp hy
    obtain ⟨r, hr, sB, r0, t⟩ := walk_ok kw l' hl y hy
    rw [← en_inj (Nat.eq_of_beq_eq_true k2) (Nat.le_of_ble_eq_true k.1)] at t
    obtain ⟨l2, h2, hr⟩ := List.mem_flatten.mp hr
    exact (word_out G Ba (hW l2 h2 r hr) h1 e0 hB n2 I h4 sB r0 t e w).elim

/-! ## The same with the table of the hub, for vertices of degree 8 whose neighbours have degrees at most 7 -/
/-- `x` has 8 letters from 4 to 7 -/
def let8 (x : List ℕ) : Bool := Nat.beq x.length 8 && x.all fun a => Nat.ble 4 a && Nat.ble a 7
/-- every word of `ra` is in `rb` under the same class, or its price in the table `HT` is above `B` -/
noncomputable def leftHT (B HT : ℕ) (ra rb : List (List ℕ × List (List ℕ))) : Bool := subs (fun x => Nat.blt B (f40 HT (cod (x.map (· - 4)))) && let8 x) ra rb

theorem left_hub {m : ℕ} {l : List ℕ} (G : StarK.Good c0 m l P.L) (Ba : StarK.base P = true) {HT : ℕ} {W : List (List Rw)} (hW : ∀ l ∈ W, ∀ r ∈ l, RwJ c0 nv P r) (kc : covD HT 16384 8 W = true)
    {B : ℕ} (h1 : c0 < 1) (e0 : P.e = 0) (hB : bud P nv 0 0 B = true) (n2 : 2 ≤ nv) (I : Geo c0 T) (h4 : ∀ v, 4 ≤ (T.nbr v).card) {ra rb : List (List ℕ × List (List ℕ))}
    (k : leftHT B HT ra rb = true) {h : Fin nv} {C : List ℕ → Prop}
    (a : ∃ n L, (n, L) ∈ ra ∧ C n ∧ ∃ u, T.edge h u ∧ ∃ x ∈ L, T.word h u ∈ Wide.imgs x) : ∃ n L, (n, L) ∈ rb ∧ C n ∧ ∃ u, T.edge h u ∧ ∃ x ∈ L, T.word h u ∈ Wide.imgs x := by
  obtain ⟨n, L, hn, c, u, e, x, hx, w⟩ := a
  rcases subs_ok k _ hn x hx with ⟨M, m, k⟩ | k
  · exact ⟨n, M, m, c, u, e, x, k, w⟩
  · rw [Bool.and_eq_true] at k
    have q := k.1
    have k := k.2
    rw [let8, Bool.and_eq_true] at k
    have x8 := Nat.eq_of_beq_eq_true k.1
    have rg : T.Regular := by
      obtain ⟨_, _, _, _, H⟩ := I.met
      exact H.sphere.toRegular
    have t : Turn (wd T h (T.turn h u)) (x.map (· - 4)) := by
      have t := (Turn.of_imgs w).low.rev
      rw [word_low rg h4 e, ← List.map_reverse, List.reverse_reverse, List.map_map] at t
      have i : ((· - 4) ∘ (· + 4) : ℕ → ℕ) = id := funext fun x => by simp
      rwa [i, List.map_id] at t
    refine (cov_out G Ba hW kc h1 e0 hB n2 I rg h4 (by rw [List.length_map, x8]) (fun a ha => ?_) (Nat.le_of_ble_eq_true q) (rg.rev (rg.corner e).c.edge) t).elim
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := List.all_eq_true.mp k.2 b hb
    rw [Bool.and_eq_true] at this
    have := Nat.le_of_ble_eq_true this.2
    omega
end Tammes.Star
#print axioms Tammes.Star.left_hub
#print axioms Tammes.Star.left_words
