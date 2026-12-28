import Tammes.JointOk8
import Tammes.BigJoint8HK
import Tammes.CutJoint8H

/-! # The kernel check JOINT with a price of the star of the vertex of degree 8 is sound (worker E)

`joint_ok8h`: as `joint_ok8` of Tammes/JointOk8.lean (worker C) for `joint8h`. Written by work/e/h8/mk3.py. -/

noncomputable section
namespace Tammes.Big.C.Jn
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt)
open Tammes.Packed
open Tammes.Cut (Part Row fc dl ve NN op com sd jd ldF ldE ldG chg Slot)
open Tammes.Star (ds pc pcI POk Hyp)
open StarK (Vl Pm f64 f40 cod)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

variable {nv : ℕ} {T : Atlas nv} {S RR r YS : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b : ℕ} {P0 : ℕ → Prop}

/-- the ring of the label 1 -/
def hb (YS : ℕ) : Row := .ring (ya YS 0) 1 L29
def rgh (YS S RR r : ℕ) : List Row := hb YS :: rgs S RR r
/-- the prices: `RH` for the ring of the label 1 -/
def prh (U : Vl) (V : View) (RH : ℕ) : Row → ℕ
  | .ring a x L => if x = 1 then RH else (Row.ring a x L).pr U V.lab 0
  | R => R.pr U V.lab 0
theorem prh_hb {U : Vl} {RH : ℕ} : prh U V RH (hb YS) = RH := by simp only [hb, prh, if_true]
theorem prh_rr {U : Vl} {RH i : ℕ} (n1 : ∀ y ∈ (rr S RR i).marks, y ≠ 1) : prh U V RH (rr S RR i) = (rr S RR i).pr U V.lab 0 := by
  have := n1 (ri S RR i).2.1 (by simp [rr, Row.marks])
  simp only [rr, prh, if_neg this]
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
    rw [this, add_comm]
    exact congrArg ((if D (hb YS) then ya YS 0 else 0) + ·) (sum_rgs _)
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
theorem hb_good {n WH : ℕ} (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (en : n = V.n) (h : hubK S n WH = true) :
    (hb YS).Good T V.n φ (h8 V) ∧ cod (L29.map fun i => h8 V i - 4) = WH := by
  subst en
  have n31 := E.n28
  unfold hubK at h
  obtain ⟨n9, h⟩ := an_iff.mp h
  obtain ⟨h1, h2⟩ := an_iff.mp h
  have n9 : 9 ≤ V.n := ble_iff.mp n9
  have h2 : codL S L29 = WH := beq_iff.mp h2
  have st : ∀ i < 8, V.lab (i + 2) ≠ 0 ∧ T.edge (φ 1) (φ (i + 2)) ∧ T.turn (φ 1) (φ (i + 2)) = φ (2 + (i + 7) % 8) := fun i hi => by
    obtain ⟨a, b⟩ := an_iff.mp (all_iff.mp h1 i hi)
    have a := blt_iff.mp a
    have b : th S 1 (i + 2) = 2 + (i + 7) % 8 := beq_iff.mp b
    rw [show Nat.add i 2 = i + 2 from rfl, dg_ok E (by omega) (by omega)] at a
    rw [th_ok E (by omega) (by omega) (by omega)] at b
    have := Re.map.edge 1 (i + 2) (by omega)
    rw [b] at this
    exact ⟨by omega, this⟩
  have mem : ∀ y ∈ L29, ∃ i < 8, y = i + 2 := by decide
  have get : ∀ i < 8, L29.getD i 0 = (8 - i) % 8 + 2 := by decide
  have ne : ∀ {i}, i ≠ 1 → h8 V i = V.lab i := fun k => if_neg k
  have e8 : h8 V 1 = 8 := if_pos rfl
  refine ⟨⟨⟨le_rfl, by omega, by rw [e8]; norm_num⟩, fun y hy => ?_, by rw [e8]; rfl, fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem y hy
    exact ⟨by omega, by omega, by rw [ne (by omega)]; exact (st i hi).1⟩
  · have hi : i < 8 := e8 ▸ hi
    exact (congrArg (fun z => T.edge (φ 1) (φ z)) (get i hi)).mpr (st _ (Nat.mod_lt _ (by norm_num))).2.1
  · have hi : i + 1 < 8 := e8 ▸ hi
    have a := (st ((8 - i) % 8) (Nat.mod_lt _ (by norm_num))).2.2
    have e9 : 2 + ((8 - i) % 8 + 7) % 8 = (8 - (i + 1)) % 8 + 2 := by omega
    have g1 := get i (by omega)
    have g2 := get (i + 1) hi
    generalize L29.getD i 0 = y1 at g1 ⊢
    generalize L29.getD (i + 1) 0 = y2 at g2 ⊢
    rw [g1, g2, a, e9]
  · rw [← h2, codL_eq E fun y hy => by obtain ⟨i, hi, rfl⟩ := mem y hy; omega]
    exact congrArg cod (List.map_congr_left fun y hy => by obtain ⟨i, hi, rfl⟩ := mem y hy; rw [ne (by omega)])

variable {nf FL WL UL ET LN CC H EN YS m k : ℕ} {G : Gr} {Jj : Jc} {c0 : ℝ} {l : List ℕ} {J : List Nd} {Q : Pm} {U : Vl} {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

/-- **The check JOINT with a price of the star of the vertex of degree 8 with its second ring is sound**: a state of the search with an accepted certificate has no completion.
`Q`: the parameters of the prices, `o` times those of the check; `U`: the prices, with statement (1) (`POk`); `Jj.B`: the budget. -/
theorem joint_ok8h {RH WH : ℕ} (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (r8 : ∀ v, (T.nbr v).card ≤ 8)
    (reg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (Hy : Hyp T c0 Y Rr g Q.q Q.e (Star.mark T)) (h0 : 0 ≤ c0) (e0 : Q.e = 0)
    (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 Rr g Q (fun _ => False) x u) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (Pk : Star.POk8 U T c0 Rr g Q)
    (hub : ∀ v u, T.edge v u → (T.nbr v).card = 8 → cod (Star.wd T v u) = WH → (RH : ℝ) ≤ Star.Rs T (pcI T c0 Rr g Q fun y => y = v ∨ T.edge v y) v)
    (oS : Q.S = Jj.o * Jj.S) (oq : Q.q = Jj.o * Jj.q) (ob : Q.b = Jj.o * Jj.b) (hB : ds T (pc T c0 Rr g Q) ≤ 3 * Jj.B) {R s : ℕ}
    (h : joint8h U Jj RH WH G nv S nf FL R EN WL UL ET s LN CC H k YS r RR = true) : False := by
  have n31 := E.n28
  have rg := ht.toRegular
  unfold joint8h at h
  rw [force_eq, nn_ok E] at h
  obtain ⟨r9, h⟩ := an_iff.mp h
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
  obtain ⟨h1', h⟩ := an_iff.mp h
  obtain ⟨n1, h1'⟩ := an_iff.mp h1'
  obtain ⟨d1, h1'⟩ := an_iff.mp h1'
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have hfin := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at hfin
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  generalize sm R _ = EM at hf
  have r9 : r ≤ 7 := ble_iff.mp r9
  have n1 : 1 ≤ V.n := blt_iff.mp n1
  have c1 : bt (cnt S FL 58 nf) 1 = 8 := beq_iff.mp h1'
  have l1 : V.lab 1 ≠ 0 := by rw [← dg_ok E le_rfl (by omega)]; have := blt_iff.mp d1; omega
  have P0' := pre_ok E Re ho
  have c8 : (T.nbr (φ 1)).card = 8 := by
    have a := fc_le8 P0' rg le_rfl n1
    rw [← cnt_ok8 E P0' rg r8 le_rfl n1, c1] at a
    exact le_antisymm (r8 _) a
  have hn : nf + 4 ≤ 2 * nv := ble_iff.mp hn
  have P := part_ok8 E Re n1 l1 c8 (fun v hv => reg v _ c8 hv) ho
  have r4 : ∀ v, 4 ≤ (T.nbr v).card := fun v => by
    by_cases e : v = φ 1
    · rw [e, c8]; norm_num
    · exact (reg v _ c8 e).1
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  -- the rings
  have good : ∀ i < r, (rr S RR i).Good T V.n φ V.lab := fun i hi => rng_good E Re (an_iff.mp (all_iff.mp hr i hi)).1
  have no1 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y ≠ 1 := fun i hi y hy e => by
    have k := (an_iff.mp (all_iff.mp hr i hi)).2
    rw [rng_eq] at k
    have := no1_iff.mp k y hy
    omega
  have g32 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32 := fun i hi => good_lt n31 (good i hi)
  have rle := fun {x : ℕ} (hx : x < 32) => (congrArg (rl · x) hRL).trans (rl_h (YS := YS) r9 g32 hx)
  clear hRL
  rw [rpr_eq E good] at hfin
  let K := 3 * k
  have hK : Nat.mul 3 k = K := rfl
  rw [hK] at hf hfin
  -- the loads
  have F0 : ∀ i < nf, fl YS RL (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = ldF (ya YS) (rgh YS S RR r) (fac S FL 58 i) := fun i hi => by
    have a := P.lab _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    have b := P.lt _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    unfold fl ldF
    rw [rle (by omega), rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_h, lor_h, su_h r9]
    simp only [Nat.add_eq]; ring
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => jface_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, x ≤ 31 → y ≤ 31 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok8 E P0' hx hy
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ x ≤ 31 ∧ y ≤ 31 := fun {x y} hp => by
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
      rw [rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_h, su_h r9]; rfl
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
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok8 E P0' rg r8 x1 x2
  have hv' : ∀ x, 1 ≤ x → x ≤ V.n → x ≠ 1 → vok G S (cnt S FL 58 nf) WL LN s x = true ∧ jok S (cnt S FL 58 nf) YS RL k x = true := fun x x1 x2 x3 => by
    have := (oor_iff.mp (all_iff.mp hv (x - 1) (by omega))).resolve_left fun k => by have := beq_iff.mp k; omega
    rw [show Nat.add (x - 1) 1 = x from Nat.sub_add_cancel x1] at this
    exact an_iff.mp this
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) (x3 : x ≠ 1) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
    (hv' x x1 x2 x3).1
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => jvb_ok (U := U) (S0 := Q.S) (WL := WL) (ET := ET) (YS := YS) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 7 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [qu_ok E (by omega), Nat.sub_add_cancel j4]
  rw [show Nat.mul Jj.o Jj.S = Q.S from oS.symm] at hfin
  have f1 : fc (Fs S FL 58 nf) 1 = 8 := by rw [← fcv 1 le_rfl n1, c1]
  have e1 : h8 V 1 = 8 := if_pos rfl
  have ne : ∀ {i}, i ≠ 1 → h8 V i = V.lab i := fun k => if_neg k
  have gh := hb_good (YS := YS) E Re rfl hk
  let D1 : ℤ := (ya YS 1 : ℤ) * (f64 U.L (V.lab 1 - 4) : ℕ) - (ya YS 1 : ℤ) * (f64 U.L 4 : ℕ)
  refine Cut.H8.E.joint P r4 Hy h0 e0 hp clq Pk hB O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => (Re.kn_le ht ⟨i1, i2⟩).trans (min_le_left _ _)) oS oq ob (rg := rgh YS S RR r) (p := prh U V RH) (fun A hA => ?_) (fun A hA => ?_) (k := k) (ys := ya YS)
    (fun i i1 i2 no => ?_) cn (e := ef (drt S FL 58 nf) EM CC) (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' j hj i0 i1 i2 hi => ?_)
    (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => ?_)
    (Hh := H - 13194139533312) hO (b := fun i => (jvb U Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) - 281474976710656 * (Q.S : ℕ) + if i = 1 then D1 else 0) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (jub U Q.S S UL ET k : ℕ) - 281474976710656 * (Q.S : ℕ)) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
  · rcases List.mem_cons.mp hA with rfl | hA
    · exact ⟨gh.1, trivial⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    exact ⟨good_h8 (no1 i (List.mem_range.mp hi)) (good i (List.mem_range.mp hi)), trivial⟩
  · rcases List.mem_cons.mp hA with rfl | hA
    · rw [prh_hb]
      have w := Cut.H8.ring_word P gh.1
      exact hub (φ 1) (φ 2) (gh.1.2.2.2.1 0 (by rw [e1]; norm_num)) c8 ((congrArg cod w).trans gh.2)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    rw [prh_rr (no1 i (List.mem_range.mp hi)), ← pr_h8 (no1 i (List.mem_range.mp hi))]
    refine Cut.H8.E.ring_pr P r4 rg Pk (good_h8 (no1 i (List.mem_range.mp hi)) (good i (List.mem_range.mp hi))) trivial ?_
    intro y hy
    have y3 := no1 i (List.mem_range.mp hi) y hy
    rw [ne y3]
    have y32 := g32 i (List.mem_range.mp hi) y hy
    exact lab_le E (good_pos (good i (List.mem_range.mp hi)) y hy) (by omega)
  · have x3 : i ≠ 1 := fun e => no (by subst e; exact ⟨by rw [e1]; decide, by rw [f1, e1]⟩)
    rw [ne x3] at no
    have k := (hv' i i1 i2 x3).2
    rcases oor_iff.mp k with k | k
    · refine absurd ?_ no
      unfold cl at k
      rw [force_eq, dg_ok E i1 (by omega), an_iff, blt_iff, beq_iff, fcv i i1 i2] at k
      exact ⟨by omega, k.2⟩
    · have k := ble_iff.mp k
      rwa [rle (by omega), su_h r9] at k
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
  · have x3 : i ≠ 1 := fun e => no (by subst e; exact ⟨by rw [e1]; decide, by rw [f1, e1]⟩)
    rcases VO i i1 i2 x3 with k | k
    · exact absurd k (ne x3 ▸ no)
    · exact slot_ok O hL k.1
  · refine slot_ok O hL ?_
    rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (four_iff.mp k (j - 4) (by omega)) with k | k
      · exact absurd ((quv j j4 j7).symm.trans (beq_iff.mp k)) q0
      · exact k
  · by_cases x3 : i = 1
    · subst x3
      have l7 := lab_le E le_rfl (by omega : 1 ≤ 31)
      have v := (VB 1 le_rfl n1).1 l1
      rw [f1, Nat.sub_eq_zero_of_le (by omega : V.lab 1 ≤ 8)] at v
      have v2 := tl_val (L := lm WL 1) (b := 64) (Nat.zero_le _)
      zify at v
      rw [v2] at v
      rw [f1, e1, if_pos rfl, show 8 - 4 = 4 from rfl]
      simp only [D1]
      push_cast at v ⊢
      linarith
    rw [ne x3] at li ⊢
    rw [if_neg x3, add_zero]
    have fl : fc (Fs S FL 58 nf) i ≤ V.lab i := by
      rcases VO i i1 i2 x3 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 := lab_le E i1 (by omega : i ≤ 31)
    have v := tl_val (L := lm WL i) (b := 64) (by omega : V.lab i - fc (Fs S FL 58 nf) i ≤ 64)
    have u := (VB i i1 i2).1 li
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
  · have x3 : i ≠ 1 := fun e => by subst e; rw [e1] at li; omega
    rw [ne x3] at li
    rw [if_neg x3, add_zero]
    have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 x3 with k | k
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
  · have u := jub_ok (S := S) (U := U) (S0 := Q.S) (UL := UL) (ET := ET) (m := k) (by omega : j - 4 < 4) (by rw [quv j j4 j7]; exact q0)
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
  · clear e1 f1
    have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf + nf * (Jj.b * K) := by
      rw [sum_Fs S FL 58 nf (fun i _ => (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K) mf mfe, sum_add_distrib, sum_sub_distrib]
      push_cast; simp; ring
    have e2 : ((Fs S FL 58 nf).length : ℤ) = nf := by unfold Fs; simp
    have e3 : ∑ i ∈ Icc 1 V.n, (((jvb U Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) : ℤ) - 281474976710656 * (Q.S : ℕ) + if i = 1 then D1 else 0)
        = ((∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) : ℕ) : ℤ) - 281474976710656 * (Q.S : ℕ) * V.n + D1 := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_Icc.mpr ⟨le_rfl, n1⟩), sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 7, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm4 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm4 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl, sm4_eq, sm4_eq, qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    have e5 : ((rgh YS S RR r).map fun A => A.amt * prh U V RH A).sum = ya YS 0 * RH + ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum := by
      unfold rgh
      rw [List.map_cons, List.sum_cons, prh_hb]
      exact congrArg (ya YS 0 * RH + ·) (congrArg List.sum (List.map_congr_left fun A hA => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
        rw [prh_rr (no1 i (List.mem_range.mp hi))]))
    rw [e1, e2, e3, e4, e5]
    have hfin : Jj.o * (∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + nf * (Jj.b * K)) + (K * Jj.B
        + (Q.S * (H * (2 * nv - (nf + 4)) + (sm4 (fun j => Nat.mul (qu S j) (et ET j)) + tp (∑ i ∈ range V.n, wt WL (i + 1))))
          + (∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) + ((nv - V.n) * jub U Q.S S UL ET k + ya YS 1 * f64 U.L (dg S 1 - 4)))))
        < Jj.o * (70368744177664 * nf) + (Q.S * (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm4 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))
          + (ya YS 1 * f64 U.L 4 + (ya YS 0 * RH + ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum))) := hfin
    rw [dg_ok E le_rfl (by omega : 1 ≤ 31)] at hfin
    rw [show ((3 * k : ℕ) : ℤ) = (K : ℤ) from rfl]
    obtain ⟨t, ht'⟩ : ∃ t, t = 2 * nv - (nf + 4) := ⟨_, rfl⟩
    have t1 : (t : ℤ) = 2 * nv - 4 - nf := by omega
    have u1 : ((nv - V.n : ℕ) : ℤ) = nv - V.n := by omega
    rw [← ht'] at hfin
    rw [← t1, ← u1]
    generalize nv - V.n = u at *
    generalize ya YS 0 * RH + ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum = W at *
    generalize ∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) = W1 at *
    generalize ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 = W2 at *
    generalize tp (∑ i ∈ range V.n, wt WL (i + 1)) = W3 at *
    generalize (sm4 fun j => Nat.mul (qu S j) (et ET j)) = W4 at *
    generalize (sm4 fun j => qu S j) = W5 at *
    generalize jub U Q.S S UL ET k = W6 at *
    simp only [D1]
    generalize f64 U.L (V.lab 1 - 4) = W7 at *
    generalize f64 U.L 4 = W8 at *
    zify at hfin
    push_cast at hfin ⊢
    linarith
end Tammes.Big.C.Jn
