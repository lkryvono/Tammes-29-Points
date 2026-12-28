import Tammes.OctCuts
import Tammes.OctJointK
import Tammes.CutJointO
import Tammes.JointOk8H

/-! # The kernel check JOINT for degrees 4 to 8 and a hub of degree 8 or 9 is sound (worker E)

`joint_ok`: a state of the search of `Tammes.Bigg.Oct` with an accepted certificate (`joint`, Tammes/OctJointK.lean) has no completion. Written by work/e/h8/mk7.py from Tammes/JointOk.lean,
Tammes/JointOk8H.lean and Tammes/OctCuts.lean. -/

noncomputable section
namespace Tammes.Big.C.L32.O.J
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt)
open Tammes.Packed
open Tammes.Cut (Row fc dl ve NN op com sd jd ldF ldE ldG chg Slot)
open Tammes.Star (ds pc pcI Hyp)
open Tammes.Big.C.Jn (Jc ya rl su jface fl el ld cast24 jface_ok HM_eq)
open StarK (Vl Pm f64 f40 cod)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

variable {nv : ℕ} {T : Atlas nv} {S RR r YS : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b t : ℕ} {P0 : ℕ → Prop}

theorem lo7_iff {L : List ℕ} : lo7 S L = true ↔ ∀ y ∈ L, dg S y < 8 := by
  induction L with
  | nil => simp [lo7]
  | cons y L ih => show an (Nat.blt (dg S y) 8) (lo7 S L) = true ↔ _; rw [an_iff, ih, blt_iff]; simp
theorem codL_eq (E : Rd S V) (n31 : V.n ≤ 31) : ∀ {L : List ℕ}, (∀ y ∈ L, 1 ≤ y ∧ y ≤ V.n) → codL S L = cod (L.map fun i => V.lab i - 4)
  | [], _ => rfl
  | y :: L, h => by
    have hy := h y (List.mem_cons_self ..)
    have ih := codL_eq E n31 (L := L) fun z hz => h z (List.mem_cons_of_mem _ hz)
    show dg S y - 4 + 4 * codL S L = (V.lab y - 4) + 4 * cod (L.map fun i => V.lab i - 4)
    rw [E.dg y hy.1 (by omega), ih]

/-! ## The rings -/
def ri (S RR i : ℕ) : ℕ × ℕ × List ℕ := rng S RR i fun a x L => (a, x, L)
theorem rng_eq {α : Type} (S RR i : ℕ) (k : ℕ → ℕ → List ℕ → α) : rng S RR i k = k (ri S RR i).1 (ri S RR i).2.1 (ri S RR i).2.2 := by
  unfold ri rng; simp only [force_eq]
/-- the ring `i` as a row -/
def rr (S RR i : ℕ) : Row := .ring (ri S RR i).1 (ri S RR i).2.1 (ri S RR i).2.2
theorem amt16 (S RR i : ℕ) : (ri S RR i).1 < 2 ^ 16 := by
  unfold ri rng; simp only [force_eq]; exact fd_lt 16 _ _
theorem rng_good (E : Rd S V) (n31 : V.n ≤ 31) (Re : Bigg.Oct.Real T w V b P0 Hs φ) {i : ℕ} (h : rngOK S V.n RR i = true) :
    (rr S RR i).Good T V.n φ V.lab ∧ ∀ y ∈ (rr S RR i).marks, V.lab y ≤ 7 := by
  have ed : ∀ {x y : ℕ}, 1 ≤ x ∧ x ≤ V.n → 1 ≤ y ∧ y ≤ V.n → 0 < th S x y → T.edge (φ x) (φ y) ∧ T.turn (φ x) (φ y) = φ (th S x y) := fun {x y} hx hy ht => by
    rw [E.th _ _ hx.1 (by omega) hy.1 (by omega)] at ht ⊢
    exact Re.map.edge x y (by omega)
  have d0 : ∀ {x : ℕ}, 1 ≤ x ∧ x ≤ V.n → 0 < dg S x → V.lab x ≠ 0 := fun hx h => by rw [E.dg _ hx.1 (by omega)] at h; omega
  unfold rngOK at h
  rw [rng_eq] at h
  obtain ⟨y, hL⟩ : ∃ y, (ri S RR i).2.2 = ring S (ri S RR i).2.1 (dg S (ri S RR i).2.1) y := by
    unfold ri rng; simp only [force_eq]; exact ⟨_, rfl⟩
  unfold rr
  generalize (ri S RR i).2.2 = L at *
  generalize (ri S RR i).2.1 = x at *
  obtain ⟨h, h7⟩ := an_iff.mp h
  obtain ⟨h1, h2⟩ := an_iff.mp h
  have h7 := lo7_iff.mp h7
  obtain ⟨a1, a2⟩ := an_iff.mp h1
  have a1 := idk_iff.mp a1
  have h2 := rngK_iff.mp h2
  have ln : L.length = V.lab x := by rw [hL, ring_len, E.dg _ a1.1 (by omega)]
  have at' : ∀ i, i < V.lab x → L.getD i 0 ∈ L := fun i hi => by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  refine ⟨?_, fun y hy => ?_⟩
  swap
  · have k : 1 ≤ y ∧ y ≤ V.n := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact a1
      · exact (h2 y hy).1
    have := h7 y hy
    rw [E.dg _ k.1 (by omega)] at this; omega
  refine ⟨⟨a1.1, a1.2, d0 a1 (blt_iff.mp a2)⟩, fun y hy => ⟨(h2 y hy).1.1, (h2 y hy).1.2, d0 (h2 y hy).1 (h2 y hy).2.1⟩, ln, fun i hi => (ed a1 (h2 _ (at' i hi)).1 (h2 _ (at' i hi)).2.2).1, fun i hi => ?_⟩
  rw [(ed a1 (h2 _ (at' i (by omega))).1 (h2 _ (at' i (by omega))).2.2).2]
  congr 1
  rw [hL, ring_next S x _ y i (by rw [E.dg _ a1.1 (by omega)]; exact hi)]

/-! ## The loads -/
def rgs (S RR r : ℕ) : List Row := (List.range r).map (rr S RR)
theorem sum_rgs (f : Row → ℕ) : ((rgs S RR r).map f).sum = ∑ i ∈ range r, f (rr S RR i) := by
  unfold rgs
  induction r with
  | zero => rfl
  | succ r ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih, sum_range_succ]; simp
/-- the amounts of the rings with a property -/
def lnr (S RR : ℕ) (D : Row → Prop) (i : ℕ) : ℕ := if D (rr S RR i) then (ri S RR i).1 else 0
theorem lnr_le (S RR : ℕ) (D : Row → Prop) (i : ℕ) : lnr S RR D i ≤ 65535 := by unfold lnr; have := amt16 S RR i; split_ifs <;> omega
theorem lnr_lt (S RR : ℕ) (D : Row → Prop) (i : ℕ) : lnr S RR D i < 2 ^ 24 := lt_of_le_of_lt (lnr_le S RR D i) (by norm_num)
theorem rlm_eq (g : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32) : rlm S RR r = packSum 192 32 fun x => packSum 24 r (lnr S RR fun R => x ∈ R.marks) := by
  have e1 : ∀ i < r, (rng S RR i fun a x L => Nat.shiftLeft (Nat.mul a (ms 192 (List.cons x L))) (Nat.mul 24 i)) = packSum 192 32 fun x => lnr S RR (fun R => x ∈ R.marks) i * 2 ^ (24 * i) := by
    intro i hi
    rw [rng_eq]
    show ((ri S RR i).1 * ms 192 (rr S RR i).marks) <<< (24 * i) = _
    rw [Nat.shiftLeft_eq, ms_eq (by norm_num) (g i hi), mul_assoc, mul_comm (packSum _ _ _), ← mul_assoc, ← packSum_mul]
    refine packSum_congr _ _ fun j _ => ?_
    unfold lnr rr Row.marks
    by_cases c : j ∈ (ri S RR i).2.1 :: (ri S RR i).2.2
    · rw [if_pos c, if_pos c]; ring
    · rw [if_neg c, if_neg c]; ring
  unfold rlm
  rw [sm_eq, sum_congr rfl fun i hi => e1 i (mem_range.mp hi), ← packSum_sum]
  exact packSum_congr _ _ fun x _ => rfl
theorem rl_eq (r8 : r ≤ 8) (g : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32) {x : ℕ} (hx : x < 32) : rl (rlm S RR r) x = packSum 24 r (lnr S RR fun R => x ∈ R.marks) := by
  rw [rlm_eq g]
  show fd _ (192 * x) (2 ^ 192 - 1) = _
  rw [fd_eq, ← slot_eq, slot_packSum _ _ _ (fun j _ => lt_of_lt_of_le (packSum_lt 24 r _ fun R _ => lnr_lt S RR _ R) (Nat.pow_le_pow_right (by norm_num) (by omega))) x hx]
theorem cast24 (r : ℕ) (f : ℕ → ℕ) : packSum 24 r f % 16777215 = (∑ j ∈ range r, f j) % 16777215 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : packSum 24 (r + 1) f = packSum 24 r f + f r * 2 ^ (24 * r) := by unfold packSum; rw [sum_range_succ]
    have p : 2 ^ (24 * r) % 16777215 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
    rw [e, sum_range_succ, Nat.add_mod, ih, Nat.mul_mod, p, mul_one, Nat.mod_mod, ← Nat.add_mod]
theorem su_ok (r8 : r ≤ 8) (D : Row → Prop) : su (packSum 24 r (lnr S RR D)) = chg (rgs S RR r) D := by
  have a : chg (rgs S RR r) D = ∑ i ∈ range r, lnr S RR D i := sum_rgs _
  have d : ∑ i ∈ range r, lnr S RR D i ≤ r * 65535 := by
    refine (sum_le_sum fun i _ => lnr_le S RR D i).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  show packSum 24 r (lnr S RR D) % 16777215 = _
  rw [cast24, a, Nat.mod_eq_of_lt (by omega)]
theorem lor_ok (D E' : Row → Prop) : packSum 24 r (lnr S RR D) ||| packSum 24 r (lnr S RR E') = packSum 24 r (lnr S RR fun R => D R ∨ E' R) := by
  rw [packSum_or _ _ _ _ (fun R _ => lnr_lt S RR _ R) fun R _ => lnr_lt S RR _ R]
  refine packSum_congr _ _ fun R _ => ?_
  unfold lnr
  by_cases c : D (rr S RR R) <;> by_cases d : E' (rr S RR R) <;> simp [c, d]

/-! ## The ring of the hub -/
/-- the ring of the label 1 -/
def hb (YS : ℕ) : Row := .ring (ya YS 0) 1 L29
def rgh (YS S RR r : ℕ) : List Row := if ya YS 0 = 0 then rgs S RR r else hb YS :: rgs S RR r
theorem ya_lt (YS x : ℕ) : ya YS x ≤ 65535 := Nat.le_of_lt_succ (fd_lt 16 _ _)
def lnh (YS S RR r : ℕ) (D : Row → Prop) (i : ℕ) : ℕ := if i = 7 then (if D (hb YS) then ya YS 0 else 0) else if i < r then lnr S RR D i else 0
theorem lnh_le (D : Row → Prop) (i : ℕ) : lnh YS S RR r D i ≤ 65535 := by
  unfold lnh; have := ya_lt YS 0; have := lnr_le S RR D i; split_ifs <;> omega
theorem lnh_lt (D : Row → Prop) (i : ℕ) : lnh YS S RR r D i < 2 ^ 24 := lt_of_le_of_lt (lnh_le D i) (by norm_num)
theorem sum_h (r7 : r ≤ 7) (D : Row → Prop) (f : ℕ → ℕ) : ∑ i ∈ range 8, lnh YS S RR r D i * f i = ∑ i ∈ range r, lnr S RR D i * f i + (if D (hb YS) then ya YS 0 else 0) * f 7 := by
  rw [sum_range_succ]
  congr 1
  · rw [← sum_subset (range_subset_range.mpr r7) fun i hi k => by
      have a := mem_range.mp hi; have b : ¬ i < r := fun h => k (mem_range.mpr h)
      unfold lnh; rw [if_neg (by omega), if_neg b, zero_mul]]
    refine sum_congr rfl fun i hi => ?_
    have a := mem_range.mp hi
    unfold lnh; rw [if_neg (by omega), if_pos a]
theorem HM_eq : HM = packSum 192 32 fun x => if x ∈ (1 :: L29) then 2 ^ (24 * 7) else 0 := by
  unfold packSum; decide +kernel
theorem rl_h (r7 : r ≤ 7) (g : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32) {x : ℕ} (hx : x < 32) :
    rl (Nat.add (Nat.mul HM (ya YS 0)) (rlm S RR r)) x = packSum 24 8 (lnh YS S RR r fun R => x ∈ R.marks) := by
  have e : Nat.add (Nat.mul HM (ya YS 0)) (rlm S RR r) = packSum 192 32 fun x => packSum 24 8 (lnh YS S RR r fun R => x ∈ R.marks) := by
    show HM * ya YS 0 + rlm S RR r = _
    rw [add_comm, mul_comm]
    rw [rlm_eq g, HM_eq, ← packSum_mul, ← packSum_add]
    refine packSum_congr _ _ fun j _ => ?_
    unfold packSum
    rw [sum_h r7]
    congr 1
    have k : j ∈ (hb YS).marks ↔ j ∈ 1 :: L29 := Iff.rfl
    by_cases c : j ∈ 1 :: L29
    · rw [if_pos c, if_pos (k.mpr c)]
    · rw [if_neg c, if_neg fun h => c (k.mp h), mul_zero, zero_mul]
  rw [e]
  show fd _ (192 * x) (2 ^ 192 - 1) = _
  rw [fd_eq, ← slot_eq, slot_packSum _ _ _ (fun j _ => packSum_lt 24 8 _ fun R _ => lnh_lt _ R) x hx]
theorem su_h (r7 : r ≤ 7) (D : Row → Prop) : su (packSum 24 8 (lnh YS S RR r D)) = chg (rgh YS S RR r) D := by
  have a : chg (rgh YS S RR r) D = ∑ i ∈ range 8, lnh YS S RR r D i := by
    have := sum_h (YS := YS) (S := S) (RR := RR) r7 D fun _ => 1
    simp only [mul_one] at this
    rw [this]
    unfold rgh
    split_ifs with c d d
    · exact (sum_rgs _).trans (by rw [c, add_zero]; rfl)
    · exact (sum_rgs _).trans (add_zero _).symm
    · rw [add_comm]; exact congrArg₂ (· + ·) (if_pos d) (sum_rgs _)
    · rw [add_comm]; exact congrArg₂ (· + ·) (if_neg d) (sum_rgs _)
  have d : ∑ i ∈ range 8, lnh YS S RR r D i ≤ 8 * 65535 := by
    refine (sum_le_sum fun i _ => lnh_le D i).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  show packSum 24 8 (lnh YS S RR r D) % 16777215 = _
  rw [cast24, a, Nat.mod_eq_of_lt (by omega)]
theorem lor_h (D E' : Row → Prop) : packSum 24 8 (lnh YS S RR r D) ||| packSum 24 8 (lnh YS S RR r E') = packSum 24 8 (lnh YS S RR r fun R => D R ∨ E' R) := by
  rw [packSum_or _ _ _ _ (fun R _ => lnh_lt _ R) fun R _ => lnh_lt _ R]
  refine packSum_congr _ _ fun R _ => ?_
  unfold lnh lnr
  by_cases a : R = 7
  · simp only [if_pos a]
    by_cases c : D (hb YS) <;> by_cases d : E' (hb YS) <;> simp [c, d]
  · simp only [if_neg a]
    by_cases b : R < r
    · simp only [if_pos b]
      by_cases c : D (rr S RR R) <;> by_cases d : E' (rr S RR R) <;> simp [c, d]
    · simp only [if_neg b]; rfl

/-- the test of the ring of the label 1 -/
theorem hb_good {n WH : ℕ} (E : Rd S V) (n31 : V.n ≤ 31) (Re : Bigg.Oct.Real T w V b P0 Hs φ) (en : n = V.n) (h : hubK S n WH = true) :
    (hb YS).Good T V.n φ V.lab ∧ cod (L29.map fun i => V.lab i - 4) = WH ∧ V.lab 1 = 8 ∧ ∀ i ∈ L29, V.lab i ≤ 7 := by
  subst en
  unfold hubK at h
  obtain ⟨n9, h⟩ := an_iff.mp h
  obtain ⟨l1, h⟩ := an_iff.mp h
  obtain ⟨h1, h2⟩ := an_iff.mp h
  have n9 : 9 ≤ V.n := ble_iff.mp n9
  have l1 := beq_iff.mp l1
  rw [E.dg 1 le_rfl (by omega)] at l1
  have h2 : codL S L29 = WH := beq_iff.mp h2
  have st : ∀ i < 8, (V.lab (i + 2) ≠ 0 ∧ V.lab (i + 2) ≤ 7) ∧ T.edge (φ 1) (φ (i + 2)) ∧ T.turn (φ 1) (φ (i + 2)) = φ (2 + (i + 7) % 8) := fun i hi => by
    obtain ⟨a, b⟩ := an_iff.mp (all_iff.mp h1 i hi)
    obtain ⟨a, a'⟩ := an_iff.mp a
    have a := blt_iff.mp a
    have a' := blt_iff.mp a'
    have b : th S 1 (i + 2) = 2 + (i + 7) % 8 := beq_iff.mp b
    rw [show Nat.add i 2 = i + 2 from rfl, E.dg (i + 2) (by omega) (by omega)] at a a'
    rw [E.th 1 (i + 2) (by omega) (by omega) (by omega) (by omega)] at b
    have := Re.map.edge 1 (i + 2) (by omega)
    rw [b] at this
    exact ⟨by omega, this⟩
  have mem : ∀ y ∈ L29, ∃ i < 8, y = i + 2 := by decide
  have get : ∀ i < 8, L29.getD i 0 = (8 - i) % 8 + 2 := by decide
  refine ⟨⟨⟨le_rfl, by omega, by rw [l1]; norm_num⟩, fun y hy => ?_, by rw [l1]; rfl, fun i hi => ?_, fun i hi => ?_⟩, ?_, l1, fun y hy => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem y hy
    exact ⟨by omega, by omega, (st i hi).1.1⟩
  · have hi : i < 8 := l1 ▸ hi
    exact (congrArg (fun z => T.edge (φ 1) (φ z)) (get i hi)).mpr (st _ (Nat.mod_lt _ (by norm_num))).2.1
  · have hi : i + 1 < 8 := l1 ▸ hi
    have a := (st ((8 - i) % 8) (Nat.mod_lt _ (by norm_num))).2.2
    have e9 : 2 + ((8 - i) % 8 + 7) % 8 = (8 - (i + 1)) % 8 + 2 := by omega
    have g1 := get i (by omega)
    have g2 := get (i + 1) hi
    generalize L29.getD i 0 = y1 at g1 ⊢
    generalize L29.getD (i + 1) 0 = y2 at g2 ⊢
    rw [g1, g2, a, e9]
  · rw [← h2, codL_eq E n31 fun y hy => by obtain ⟨i, hi, rfl⟩ := mem y hy; omega]
  · obtain ⟨i, hi, rfl⟩ := mem y hy
    exact (st i hi).1.2

theorem good_congr {A : Row} {n : ℕ} {h h' : ℕ → ℕ} (e : ∀ i ∈ A.marks, h' i = h i) (g : A.Good T n φ h) : A.Good T n φ h' := by
  cases A with
  | one a x => exact g
  | two a x y =>
    simp only [Row.Good] at g ⊢
    rw [e x (by simp [Row.marks]), e y (by simp [Row.marks])]; exact g
  | ring a x L =>
    simp only [Row.Good] at g ⊢
    rw [e x (by simp [Row.marks])]
    exact ⟨g.1, fun y hy => by rw [e y (by simp [Row.marks, hy])]; exact g.2.1 y hy, g.2.2⟩
theorem pr_congr {A : Row} {U : Vl} {z : ℕ} {h h' : ℕ → ℕ} (e : ∀ i ∈ A.marks, h' i = h i) : A.pr U h' z = A.pr U h z := by
  cases A with
  | one a x => simp only [Row.pr, e x (by simp [Row.marks])]
  | two a x y => simp only [Row.pr, e x (by simp [Row.marks]), e y (by simp [Row.marks])]
  | ring a x L =>
    simp only [Row.pr, e x (by simp [Row.marks])]
    rw [List.map_congr_left fun i hi => by rw [e i (by simp [Row.marks, hi])]]
/-- the prices: `RH` for the ring of the label 1 -/
def prh (U : Vl) (V : View) (YS RH : ℕ) (A : Row) : ℕ := if 1 ∈ A.marks ∧ ya YS 0 ≠ 0 then RH else A.pr U V.lab 0

/-! ## The vertices -/
theorem jvb_ok {U : Vl} {t S0 c WL ET YS x d f k : ℕ} (h1 : dh t S x = d) (h2 : bt c x = f) (h3 : kn S x = k) :
    (d ≠ 0 → S0 * tl (d - f) (lm WL x) 64 ≤ jvb U t S0 S c WL ET YS x + ya YS x * f64 U.L (d - 4))
      ∧ (d = 0 → ∀ j < 5, qu S j ≠ 0 → k ≤ j + 4 → S0 * (tl (j + 4 - f) (lm WL x) 96 - et ET j) ≤ jvb U t S0 S c WL ET YS x + ya YS x * f64 U.L j) := by
  unfold jvb
  simp only [force_eq]
  rw [h1, h2, h3, ite_eq]
  refine ⟨fun d0 => ?_, fun d0 j hj q0 kj => ?_⟩
  · rw [if_pos (blt_iff.mpr (by omega))]; 
    show S0 * tl (d - f) (lm WL x) 64 ≤ S0 * tl (d - f) (lm WL x) 64 - ya YS x * f64 U.L (d - 4) + ya YS x * f64 U.L (d - 4)
    omega
  · rw [if_neg (fun k => by have := blt_iff.mp k; omega)]
    have := mx5_le (f := fun j => ite (al S k j) (Nat.sub (Nat.mul S0 (Nat.sub (tl (Nat.sub (Nat.add j 4) f) (lm WL x) 96) (fd ET (Nat.mul 48 j) 281474976710655))) (Nat.mul (ya YS x) (f64 U.L j))) 0) hj
    try dsimp only at this
    rw [ite_eq, if_pos (al_iff.mpr ⟨by omega, kj⟩)] at this
    have this : S0 * (tl (j + 4 - f) (lm WL x) 96 - et ET j) - ya YS x * f64 U.L j ≤ _ := this
    omega
theorem jub_ok {U : Vl} {S0 UL ET m j : ℕ} (hj : j < 5) (q0 : qu S j ≠ 0) : S0 * (tl (j + 4) (lm UL j) 96 + tp (wt UL j) - et ET j) ≤ jub U S0 S UL ET m + m * f64 U.L j := by
  have := mx5_le (f := fun j => ite (Nat.blt 0 (qu S j))
    (Nat.sub (Nat.mul S0 (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655))) (Nat.mul m (f64 U.L j))) 0) hj
  try dsimp only at this
  rw [ite_eq, if_pos (blt_iff.mpr (by omega))] at this
  have this : S0 * (tl (j + 4) (lm UL j) 96 + tp (wt UL j) - et ET j) - m * f64 U.L j ≤ jub U S0 S UL ET m := this
  omega
theorem rpr_eq (E : Rd S V) (n31 : V.n ≤ 31) {U : Vl} (g : ∀ i < r, (rr S RR i).Good T V.n φ V.lab) : rpr U S RR r = ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum := by
  rw [sum_rgs]
  unfold rpr
  rw [sm_eq]
  refine sum_congr rfl fun i hi => ?_
  have g := g i (mem_range.mp hi)
  rw [rng_eq]
  unfold rr at g ⊢
  simp only [Row.amt, Row.pr]
  rw [E.dg _ g.1.1 (by have := g.1.2.1; omega), codL_eq E n31 fun y hy => ⟨(g.2.1 y hy).1, (g.2.1 y hy).2.1⟩]; rfl


/-! ## The assembly -/
theorem sub_cast (a b : ℕ) : (a : ℤ) - b ≤ ((a - b : ℕ) : ℤ) := by omega
variable {nf FL WL UL ET LN CC H EN m k : ℕ} {G : Gr} {Jj : Jc} {c0 : ℝ} {l : List ℕ} {J : List Nd} {Q : Pm} {U : Vl} {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

/-- **The check JOINT is sound**: a state of the search with an accepted certificate has no completion. `t = 8`: all degrees 4 to 8; `t = 9`: at most one vertex has degree 9.
`Q`: the parameters of the prices, `o` times those of the check; `U`: the prices, with statement (1); `Jj.B`: the budget; `hub`: the price of the star of a vertex of degree 8 with its second ring. -/
theorem joint_ok {RH WH : ℕ} (O : GrOk G c0 m l J) (E : Rd S V) (Re : Bigg.Oct.Real T w V b P0 Hs φ) (ht : T.Sphere) (tt : t = 8 ∨ t = 9) (r9 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9)
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (Hy : Hyp T c0 Y Rr g Q.q Q.e (Star.mark T)) (h0 : 0 ≤ c0) (e0 : Q.e = 0)
    (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 Rr g Q (fun _ => False) x u) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (Pk : Star.POk8 U T c0 Rr g Q)
    (hub : t = 8 → ∀ v u, T.edge v u → (T.nbr v).card = 8 → (∀ z, T.edge v z → (T.nbr z).card ≤ 7) → cod (Star.wd T v u) = WH → (RH : ℝ) ≤ Star.Rs T (pcI T c0 Rr g Q fun y => y = v ∨ T.edge v y) v)
    (oS : Q.S = Jj.o * Jj.S) (oq : Q.q = Jj.o * Jj.q) (ob : Q.b = Jj.o * Jj.b) (hB : ds T (pc T c0 Rr g Q) ≤ 3 * Jj.B) {R s : ℕ}
    (h : joint U Jj RH WH t G nv S nf FL R EN WL UL ET s LN CC H k YS r RR = true) : False := by
  have rg := ht.toRegular
  unfold joint at h
  rw [force_eq, E.n] at h
  obtain ⟨n31, h⟩ := an_iff.mp h
  have n31 : V.n ≤ 31 := ble_iff.mp n31
  obtain ⟨r7, h⟩ := an_iff.mp h
  have r7 : r ≤ 7 := ble_iff.mp r7
  obtain ⟨hk, h⟩ := an_iff.mp h
  obtain ⟨hr, h⟩ := an_iff.mp h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  obtain ⟨RL, hRL⟩ : ∃ RL, RL = Nat.add (Nat.mul HM (ya YS 0)) (rlm S RR r) := ⟨_, rfl⟩
  rw [← hRL] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2] at h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨hub1, h⟩ := an_iff.mp h
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hj, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have hfin := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at hfin
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  generalize Nat.shiftLeft (sm R _) 3531 = EM at hf
  have hub9 : 8 < t → 1 ≤ V.n ∧ V.lab 1 ≠ 0 ∧ bt (cnt S FL 58 nf) 1 = 9 := fun t8 => by
    rcases oor_iff.mp hub1 with k | k
    · have := beq_iff.mp k; omega
    · obtain ⟨a, k⟩ := an_iff.mp k
      obtain ⟨b, c⟩ := an_iff.mp k
      have a := blt_iff.mp a
      have b := blt_iff.mp b
      rw [E.dg 1 le_rfl (by norm_num)] at b
      exact ⟨a, by omega, beq_iff.mp c⟩
  have P1 := pre_ok E Re ho
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok E P1 rg (fun v => (r9 v).2) x1 x2
  have c9 : 8 < t → (T.nbr (φ 1)).card = 9 := fun t8 => by
    obtain ⟨a, -, c⟩ := hub9 t8
    have := fc_le8 P1 rg le_rfl a
    rw [← fcv 1 le_rfl a, c] at this
    exact le_antisymm (r9 _).2 this
  have hn : nf + 4 ≤ 2 * nv := ble_iff.mp hn
  have P := part_ok8 E Re (fun t8 => (hub9 t8).1) (fun t8 => (hub9 t8).2.1) (fun t8 => by rw [c9 t8]; omega)
    (fun v hv => ⟨(r9 v).1, reg v (φ 1) fun t8 => ⟨by rw [c9 t8]; norm_num, hv t8⟩⟩) ho
  have r4 : ∀ v, 4 ≤ (T.nbr v).card := fun v => (r9 v).1
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  -- the labels
  have l8 : 8 < t → V.lab 1 = 8 := fun t8 => by
    obtain ⟨a, b, -⟩ := hub9 t8
    rw [Re.lab 1 ⟨le_rfl, a⟩ b]
    show min _ 8 = 8
    rw [c9 t8]; rfl
  have ne : ∀ {i}, V.lab i ≤ 7 → h8 t V i = V.lab i := fun {i} k => if_neg fun c => by have := l8 c.2; rw [c.1] at k; omega
  -- the rings
  have gd := fun i (hi : i < r) => rng_good E n31 Re (all_iff.mp hr i hi)
  have good : ∀ i < r, (rr S RR i).Good T V.n φ V.lab := fun i hi => (gd i hi).1
  have g32 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32 := fun i hi => Big.C.good_lt n31 (good i hi)
  have rle := fun {x : ℕ} (hx : x < 32) => (congrArg (rl · x) hRL).trans (rl_h (YS := YS) r7 g32 hx)
  clear hRL
  rw [rpr_eq E n31 good] at hfin
  let K := 3 * k
  have hK : Nat.mul 3 k = K := rfl
  rw [hK] at hf hfin
  have gh : ya YS 0 ≠ 0 → t = 8 ∧ (hb YS).Good T V.n φ V.lab ∧ cod (L29.map fun i => V.lab i - 4) = WH ∧ V.lab 1 = 8 ∧ ∀ i ∈ L29, V.lab i ≤ 7 := fun y0 => by
    rcases oor_iff.mp hk with k | k
    · exact absurd (beq_iff.mp k) y0
    · obtain ⟨a, b⟩ := an_iff.mp k
      exact ⟨beq_iff.mp a, hb_good E n31 Re rfl b⟩
  have h8V : t = 8 → h8 t V = V.lab := fun e => funext fun i => if_neg fun c => by omega
  have mr : ∀ A ∈ rgh YS S RR r, (ya YS 0 ≠ 0 ∧ A = hb YS) ∨ ∃ i < r, A = rr S RR i := fun A hA => by
    unfold rgh at hA
    split_ifs at hA with c
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA; exact .inr ⟨i, List.mem_range.mp hi, rfl⟩
    · rcases List.mem_cons.mp hA with e | hA
      · exact .inl ⟨c, e⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA; exact .inr ⟨i, List.mem_range.mp hi, rfl⟩
  have prr : ∀ i < r, prh U V YS RH (rr S RR i) = (rr S RR i).pr U V.lab 0 := fun i hi => if_neg fun c => by
    have a := (gd i hi).2 1 c.1
    have b := (gh c.2).2.2.2.1
    omega
  -- the loads
  have F0 : ∀ i < nf, fl YS RL (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = ldF (ya YS) (rgh YS S RR r) (fac S FL 58 i) := fun i hi => by
    have a := P.lab _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    have b := P.lt _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    unfold fl ldF
    rw [rle (by omega), rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_h, lor_h, su_h r7]
    simp only [Nat.add_eq]; ring
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => jface_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, 1 ≤ x ∧ x ≤ 31 → 1 ≤ y ∧ y ≤ 31 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok E P1 hx.1 (by omega) hy.1 (by omega)
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ (1 ≤ x ∧ x ≤ 31) ∧ (1 ≤ y ∧ y ≤ 31) := fun {x y} hp => by
    have i := P.ids hp
    refine ⟨fun e => ?_, by omega, by omega⟩
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    have t := P.tri f hf'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with k | k | k
    · exact rg.ne t.a.edge (by rw [← k.1, ← k.2, e])
    · exact rg.ne t.b.edge (by rw [← k.1, ← k.2, e])
    · exact rg.ne t.c.edge (by rw [← k.1, ← k.2, e])
  have E0 : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → el (drt S FL 58 nf) YS RL K x y = ldG (ya YS) (rgh YS S RR r) (Fs S FL 58 nf) K x y := fun {x y} hx => by
    have i := ids hx
    unfold el ld ldG
    have c' : an (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y)) (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 y) x)) = true ↔ (y, x) ∈ (Fs S FL 58 nf).flatMap dl := by
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]; exact and_iff_right hx
    rw [ite_eq]
    by_cases c : (y, x) ∈ (Fs S FL 58 nf).flatMap dl
    · rw [if_pos (c'.mpr c), if_pos c]
      unfold ldE
      rw [rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_h, su_h r7]; rfl
    · rw [if_neg fun h => c (c'.mp h), if_neg c]
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o := ord_facts ho hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have at1 : ∀ {p : ℕ → Prop} {x : ℕ}, 1 ≤ x → p (x - 1 + 1) → p x := fun {p x} x1 h => by rwa [Nat.sub_add_cancel x1] at h
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dh_ok (t := t) E x1 (by omega)) (fcv x x1 x2) (E.kn x x1 x2)
    (at1 (p := fun x => vok t G S (cnt S FL 58 nf) WL LN s x = true) x1 (all_iff.mp hv (x - 1) (by omega)))
  have VJ := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => at1 (p := fun x => jok t S (cnt S FL 58 nf) YS RL k x = true) x1 (all_iff.mp hj (x - 1) (by omega))
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => jvb_ok (U := U) (S0 := Q.S) (WL := WL) (ET := ET) (YS := YS) (dh_ok (t := t) E x1 (by omega)) (fcv x x1 x2) (E.kn x x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 8 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [E.qu _ (by omega), Nat.sub_add_cancel j4]
  rw [show Nat.mul Jj.o Jj.S = Q.S from oS.symm] at hfin
  refine Cut.O8.joint P r4 Hy h0 e0 hp clq Pk hB O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => kn_le Re ht ⟨i1, i2⟩) oS oq ob (rg := rgh YS S RR r) (p := prh U V YS RH) (fun A hA => ?_) (fun A hA => ?_) (k := k) (ys := ya YS)
    (fun i i1 i2 no => ?_) cn (e := ef (drt S FL 58 nf) EM CC) (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' j hj i0 i1 i2 hi => ?_)
    (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => ?_)
    (Hh := H - 13194139533312) hO (b := fun i => (jvb U t Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) - 281474976710656 * (Q.S : ℕ)) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (jub U Q.S S UL ET k : ℕ) - 281474976710656 * (Q.S : ℕ)) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
  · rcases mr A hA with ⟨y0, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain ⟨t8, g, -⟩ := gh y0
      exact ⟨h8V t8 ▸ g, trivial⟩
    · exact ⟨good_congr (fun y hy => ne ((gd i hi).2 y hy)) (good i hi), trivial⟩
  · rcases mr A hA with ⟨y0, rfl⟩ | ⟨i, hi, rfl⟩
    · obtain ⟨t8, g, g2, g3, g4⟩ := gh y0
      have g' : (hb YS).Good T V.n φ (h8 t V) := h8V t8 ▸ g
      rw [show prh U V YS RH (hb YS) = RH from if_pos ⟨by simp [hb, Row.marks], y0⟩]
      have w := Cut.O8.ring_word P g'
      rw [h8V t8] at w
      have n1 : 1 ≤ V.n := g.1.2.1
      have c8 : (T.nbr (φ 1)).card = 8 := by rw [P.deg 1 le_rfl n1 (by rw [h8V t8, g3]; norm_num), h8V t8, g3]
      refine hub t8 (φ 1) (φ 2) (g.2.2.2.1 0 (by rw [g3]; norm_num)) c8 (fun z hz => ?_) ((congrArg cod w).trans g2)
      obtain ⟨i, hi, e⟩ := Cut.O8.ring_all P r4 rg g' hz
      have k := g.2.1 i hi
      rw [← e, P.deg i k.1 k.2.1 (by rw [h8V t8]; exact k.2.2), h8V t8]
      exact g4 i hi
    · have e := fun y hy => ne ((gd i hi).2 y hy)
      rw [prr i hi, ← pr_congr e]
      exact Cut.O8.ring_pr P r4 rg Pk (good_congr e (good i hi)) trivial fun y hy => by rw [e y hy]; exact (gd i hi).2 y hy
  · rcases oor_iff.mp (VJ i i1 i2) with k | k
    · refine absurd ?_ no
      unfold clo at k
      rw [force_eq, dh_ok (t := t) E i1 (by omega), an_iff, blt_iff, beq_iff, fcv i i1 i2] at k
      exact ⟨by omega, k.2⟩
    · have k := ble_iff.mp k
      rwa [rle (by omega), su_h r7] at k
  · have i := ids hx
    have e2 : ef (drt S FL 58 nf) EM CC y x = op (ef (drt S FL 58 nf) EM CC x y) := by unfold ef; rw [er_symm i.1, dr_flip i.1]
    refine ⟨?_, e2⟩
    rcases Nat.lt_or_gt_of_ne i.1 with c | c
    · exact pos hx c
    · have := NN_op (pos hy c)
      rwa [e2, op_op] at this
  · have i := ids hx
    have e : er (drt S FL 58 nf) EM CC x y = CC := by
      unfold er
      rw [ite_eq, if_neg]
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]
      exact fun k => hy k.2
    unfold ef; rw [e, dec_com cc, dr_com]
  · obtain ⟨i, hi', rfl⟩ := mem_Fs.mp hf'
    have d {p : ℕ × ℕ} (hp : p ∈ dl (fac S FL 58 i)) : p ∈ (Fs S FL 58 nf).flatMap dl := List.mem_flatMap.mpr ⟨_, hf', hp⟩
    have a := (F1 i hi').2.2 (l.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj) i0 i1 i2 hi
    rw [F0 i hi', E0 (d (by simp [dl])), E0 (d (by simp [dl])), E0 (d (by simp [dl]))] at a
    rw [mfe i hi']
    refine a.trans (le_of_eq ?_)
    show _ = _ + _ * (_ - (K : ℤ))
    ring
  · rcases VO i i1 i2 with k | k
    · exact absurd k no
    · exact slot_ok O hL k.1
  · refine slot_ok O hL ?_
    rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (five_iff.mp k (j - 4) (by omega)) with k | k
      · exact absurd ((quv j j4 j7).symm.trans (beq_iff.mp k)) q0
      · exact k
  · have fl : fc (Fs S FL 58 nf) i ≤ h8 t V i := by
      rcases VO i i1 i2 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 : h8 t V i ≤ 9 := by have := E.lab i i1 (by omega); unfold h8; split_ifs <;> omega
    have v := tl_val (L := lm WL i) (b := 64) (by omega : h8 t V i - fc (Fs S FL 58 nf) i ≤ 64)
    have u := (VB i i1 i2).1 li
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
  · have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 with k | k
      · exact absurd li k.1
      · have := k.2.2 li (j - 4) (by omega) q0' (by omega); omega
    have u := (VB i i1 i2).2 li (j - 4) (by omega) q0' (by omega)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm WL i) (b := 96) (by omega : j - fc (Fs S FL 58 nf) i ≤ 96)
    have t := sub_cast (tl (j - fc (Fs S FL 58 nf) i) (lm WL i) 96) (et ET (j - 4))
    have t := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg Q.S)
    zify at u
    rw [v] at t
    push_cast [Nat.cast_sub fl] at u t
    linarith
  · have := tp_ok (wt UL (j - 4))
    push_cast; linarith
  · have u := jub_ok (S := S) (U := U) (S0 := Q.S) (UL := UL) (ET := ET) (m := k) (by omega : j - 4 < 5) (by rw [quv j j4 j7]; exact q0)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm UL (j - 4)) (b := 96) (by omega : j ≤ 96)
    have t := sub_cast (tl j (lm UL (j - 4)) 96 + tp (wt UL (j - 4))) (et ET (j - 4))
    have t := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg Q.S)
    zify at u
    rw [Nat.cast_add, v] at t
    push_cast at u t
    linarith
  · have a := tp_ok (∑ i ∈ range V.n, wt WL (i + 1))
    have e : ∑ i ∈ Icc 1 V.n, ((-(wt WL i : ℤ) : ℤ) : ℝ) = -((∑ i ∈ range V.n, wt WL (i + 1) : ℕ) : ℝ) := by
      have := sum_shift V.n fun i => -(wt WL i : ℤ)
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this ⊢
      rw [this, sum_neg_distrib]
    rw [e]; push_cast at a ⊢; linarith
  · have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf + nf * (Jj.b * K) := by
      rw [sum_Fs S FL 58 nf (fun i _ => (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K) mf mfe, sum_add_distrib, sum_sub_distrib]
      push_cast; simp; ring
    have e2 : ((Fs S FL 58 nf).length : ℤ) = nf := by unfold Fs; simp
    have e3 : ∑ i ∈ Icc 1 V.n, (((jvb U t Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) : ℤ) - 281474976710656 * (Q.S : ℕ))
        = ((∑ i ∈ range V.n, jvb U t Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) : ℕ) : ℤ) - 281474976710656 * (Q.S : ℕ) * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 8, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm5 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm5 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 8 : Finset ℕ) = {4, 5, 6, 7, 8} from rfl, sm5_eq, sm5_eq, E.qu 0 (by norm_num), E.qu 1 (by norm_num), E.qu 2 (by norm_num), E.qu 3 (by norm_num), E.qu 4 (by norm_num)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    have e6 : ((rgs S RR r).map fun A => A.amt * prh U V YS RH A).sum = ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum :=
      congrArg List.sum (List.map_congr_left fun A hA => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
        rw [prr i (List.mem_range.mp hi)])
    have e5 : ((rgh YS S RR r).map fun A => A.amt * prh U V YS RH A).sum = ya YS 0 * RH + ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum := by
      unfold rgh
      split_ifs with c
      · rw [c, zero_mul, zero_add, e6]
      · rw [List.map_cons, List.sum_cons, e6, show prh U V YS RH (hb YS) = RH from if_pos ⟨by simp [hb, Row.marks], c⟩]; rfl
    rw [e1, e2, e3, e4, e5]
    have hfin : Jj.o * (∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + nf * (Jj.b * K)) + (K * Jj.B
        + (Q.S * (H * (2 * nv - (nf + 4)) + (sm5 (fun j => Nat.mul (qu S j) (et ET j)) + tp (∑ i ∈ range V.n, wt WL (i + 1))))
          + (∑ i ∈ range V.n, jvb U t Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) + (nv - V.n) * jub U Q.S S UL ET k)))
        < Jj.o * (70368744177664 * nf) + (Q.S * (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm5 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))
          + (ya YS 0 * RH + ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum)) := hfin
    rw [show ((3 * k : ℕ) : ℤ) = (K : ℤ) from rfl]
    obtain ⟨z, ht'⟩ : ∃ z, z = 2 * nv - (nf + 4) := ⟨_, rfl⟩
    have t1 : (z : ℤ) = 2 * nv - 4 - nf := by omega
    have u1 : ((nv - V.n : ℕ) : ℤ) = nv - V.n := by omega
    rw [← ht'] at hfin
    rw [← t1, ← u1]
    generalize nv - V.n = u at *
    generalize ya YS 0 * RH + ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum = W at *
    generalize ∑ i ∈ range V.n, jvb U t Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) = W1 at *
    generalize ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 = W2 at *
    generalize tp (∑ i ∈ range V.n, wt WL (i + 1)) = W3 at *
    generalize (sm5 fun j => Nat.mul (qu S j) (et ET j)) = W4 at *
    generalize (sm5 fun j => qu S j) = W5 at *
    generalize jub U Q.S S UL ET k = W6 at *
    zify at hfin
    linarith
end Tammes.Big.C.L32.O.J
