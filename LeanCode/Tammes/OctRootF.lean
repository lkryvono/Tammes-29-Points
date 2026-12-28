import Tammes.OctUnit

/-! # The first state of a root: a fast test (worker E)

`encB` reads 1,190 fields. Most of them depend only on the length of the word. `encF` compares these with one number for each length and reads only the fields that depend on the letters:
the degrees and the free places of the neighbours of the hub, and the numbers of the degrees. -/

noncomputable section
namespace Tammes.Bigg.Oct
open Tammes.Wide (cn View)
/-- the field `k` depends on the letters -/
def dk (h k : ℕ) : Bool := (Nat.ble 2 k && Nat.ble k (h + 1)) || (Nat.ble 1090 k && Nat.ble k (1089 + h)) || Nat.ble 1185 k
/-- `M`: all other fields, `B`: their values -/
def refB (h M B : ℕ) : Bool := (List.range 1190).all fun k => dk h k ||
  (Nat.beq (Nat.land (Nat.shiftRight B (8 * k)) 2040) (spec (stV (List.replicate h 4) fun _ => 0) k) && Nat.beq (Nat.land (Nat.shiftRight M (8 * k)) 2040) 2040)
def encF (h M B w : ℕ) (V : View) : Bool := Nat.beq (Nat.land w M) B && ((List.range' 2 h).all (fun k => Nat.beq (Nat.land (Nat.shiftRight w (8 * k)) 2040) (spec V k)) &&
  ((List.range' 1090 h).all (fun k => Nat.beq (Nat.land (Nat.shiftRight w (8 * k)) 2040) (spec V k)) && (List.range' 1185 5).all (fun k => Nat.beq (Nat.land (Nat.shiftRight w (8 * k)) 2040) (spec V k))))

theorem spec_len {r r' : List ℕ} {N N' : ℕ → ℕ} (e : r.length = r'.length) {k : ℕ} (h : dk r.length k = false) : spec (stV r N) k = spec (stV r' N') k := by
  have h := Bool.eq_false_iff.mp h
  have a : ¬(2 ≤ k ∧ k ≤ r.length + 1) := fun q => h (by unfold dk; rw [Nat.ble_eq.mpr q.1, Nat.ble_eq.mpr q.2]; rfl)
  have b : ¬(1090 ≤ k ∧ k ≤ 1089 + r.length) := fun q => h (by unfold dk; rw [Nat.ble_eq.mpr q.1, Nat.ble_eq.mpr q.2]; simp)
  have c : ¬1185 ≤ k := fun q => h (by unfold dk; rw [Nat.ble_eq.mpr q]; simp)
  have g : ∀ (l : List ℕ) (j : ℕ), l.length ≤ j → l.getD j 0 = 0 := fun l j hj => List.getD_eq_default _ _ hj
  have hn : (stV r N).n = (stV r' N').n := by show r.length + 1 = r'.length + 1; rw [e]
  have ht (x y : ℕ) : (stV r N).τ x y = (stV r' N').τ x y := by unfold stV; simp only [e]
  have hk (x : ℕ) : (stV r N).kn x = (stV r' N').kn x := by unfold stV; simp only [e]
  have hm (x : ℕ) : (stV r N).mark x = (stV r' N').mark x := by unfold stV; simp only [e]
  have ho (x : ℕ) : (stV r N).occ x = (stV r' N').occ x := by unfold stV; simp only [e]
  have hl (k0 : ¬k = 0) (k1 : k ≤ 32) : (stV r N).lab k = (stV r' N').lab k := by
    show (if k = 1 then min r.length 8 else r.getD (k - 2) 0) = if k = 1 then min r'.length 8 else r'.getD (k - 2) 0
    refine ite_congr rfl (fun _ => by rw [e]) fun k2 => ?_
    rw [g r _ (by omega), g r' _ (by omega)]
  have hr (x : ℕ) (x1 : ¬x = 0) (x2 : ¬(2 ≤ x ∧ x ≤ r.length + 1)) : (stV r N).rm x = (stV r' N').rm x := by
    show (if x = 1 then 0 else r.getD (x - 2) 0 - 3) = if x = 1 then 0 else r'.getD (x - 2) 0 - 3
    refine ite_congr rfl (fun _ => rfl) fun k3 => ?_
    rw [g r _ (by omega), g r' _ (by omega)]
  unfold spec
  refine ite_congr rfl (fun _ => by rw [hn]) fun k0 => ite_congr rfl (fun k1 => by rw [hl k0 k1]) fun k1 => ite_congr rfl (fun _ => by rw [ht]) fun k2 => ite_congr rfl (fun _ => by rw [hn, hk]) fun k3 =>
    ite_congr rfl (fun k4 => by rw [hn, hr _ (by omega) (by omega)]) fun k4 => ite_congr rfl (fun _ => by rw [hm]) fun k5 => ite_congr rfl (fun _ => by rw [hn, ho]) fun k6 => absurd (by omega : 1185 ≤ k) c

theorem encF_ok {h M B w : ℕ} {r : List ℕ} {N : ℕ → ℕ} (ref : refB h M B = true) (hr : r.length = h) (e : encF h M B w (stV r N) = true) : encB w (stV r N) = true := by
  subst hr
  simp only [encF, Bool.and_eq_true] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  have e0 := Nat.eq_of_beq_eq_true e0
  refine List.all_eq_true.mpr fun k hk => ?_
  have R := List.all_eq_true.mp ref k hk
  have k1 := List.mem_range.mp hk
  have g : ∀ (p : ℕ → Bool) (a n : ℕ), (List.range' a n).all p = true → a ≤ k → k < a + n → p k = true := fun p a n h h1 h2 => List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)
  cases d : dk r.length k with
  | true =>
    simp only [dk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at d
    rcases d with (d | d) | d
    · exact g _ _ _ e1 (by omega) (by omega)
    · exact g _ _ _ e2 (by omega) (by omega)
    · exact g _ _ _ e3 (by omega) (by omega)
  | false =>
    rw [d, Bool.false_or, Bool.and_eq_true] at R
    obtain ⟨R1, R2⟩ := R
    have R1 := Nat.eq_of_beq_eq_true R1
    have R2 := Nat.eq_of_beq_eq_true R2
    rw [spec_len (r' := List.replicate r.length 4) (N' := fun _ => 0) (by simp) d, ← R1, ← e0]
    have : Nat.land (Nat.shiftRight (Nat.land w M) (8 * k)) 2040 = Nat.land (Nat.shiftRight w (8 * k)) 2040 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have t := congrArg (fun x => Nat.testBit x i) R2
      have l (a b : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_land a b i
      have s (a : ℕ) : (Nat.shiftRight a (8 * k)).testBit i = a.testBit (8 * k + i) := Nat.testBit_shiftRight (x := a) (i := 8 * k) (j := i)
      have l' (a b j : ℕ) : (Nat.land a b).testBit j = (a.testBit j && b.testBit j) := Nat.testBit_land a b j
      simp only [l, s, l'] at t ⊢
      cases h1 : Nat.testBit 2040 i with
      | false => simp
      | true => rw [h1, Bool.and_true] at t; rw [t]; simp
    rw [this]
    exact Nat.beq_refl _

/-- **A root is closed if its first state is closed**, with the fast test -/
theorem closed_fast {nv : ℕ} {J K : List ℕ → ℕ → Bool} {N : List ℕ} {h M B w : ℕ} {r : List ℕ} (ref : refB h M B = true) (h28 : ∀ k, cn N k ≤ 32) (hr : r.length = h)
    (e : encF h M B w (stV r (cn N)) = true) (c : Closes nv J K w 0 [hole (List.range' 2 r.length)]) : Closed nv J K N r := closed_shut (encF_ok ref hr e) h28 c
end Tammes.Bigg.Oct
end
#print axioms Tammes.Bigg.Oct.closed_fast
