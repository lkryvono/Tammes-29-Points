import Tammes.CutJointT
import Tammes.OctJointTK
import Tammes.OctJointCuts
import Tammes.OctCuts3

/-! # The cut JOINT in a search from a neighbour of a vertex of degree 3 is sound (worker E)

As Tammes/OctJointOk.lean and OctJointCuts.lean with the test `cutT` (no rings, amount 0 for a star of degree 3): the vertices with a mark `σ v ≠ 0` may have any degree up to 8.
`RowsT`: the prices of single stars of degree 4 to 9, for every triangulation. `nocutsT`: both orientations. Written by work/e/o29/oct/mkt3.py. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open BoxK (fld Tr)
open CertK (InF and2_iff fast_force all_iff fld_lt)
variable {nv : ℕ} {T : Atlas nv}

/-- the prices of the single stars with 4 to 9 neighbours; nothing is known about the other vertices -/
def RowsT (c0 : ℝ) (nv : ℕ) (P : Pm) (V : Vl) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  (∀ x u, T.edge x u → 0 ≤ pcI T c0 R g P (fun _ => False) x u) ∧ ∀ v, 4 ≤ (T.nbr v).card → (T.nbr v).card ≤ 9 → (f64 V.L ((T.nbr v).card - 4) : ℝ) ≤ st T (pcI T c0 R g P fun y => y = v) v

theorem rowsT {c0 : ℝ} {P : Pm} {m : ℕ} {l d : List ℕ} (G : Good c0 m l P.L) (B : base P = true) {V : Vl} {S : List Sg} (hS : ∀ r ∈ S, SgJ c0 nv P r) (cS : covS V S = true)
    {r8 : Sg} (h8 : SgJ c0 nv P r8) (n8 : r8.n = 4) (s8 : f64 V.L 4 ≤ r8.s) (z9 : f64 V.L 5 = 0) : RowsT c0 nv P V := by
  intro T Y R g H
  have C (I : Fin nv → Prop) : Cost T (pcI T c0 R g P I) := ⟨fun _ _ k => pcI_rot H k, fun _ _ k => pcI_pos G B H k⟩
  refine ⟨fun x u k => pcI_pos G B H k, fun v v4 v9 => ?_⟩
  have ca : (T.nbr v).card = cd T v + 4 := by unfold cd; omega
  rcases Nat.lt_or_ge 7 (T.nbr v).card with l7 | l7
  · rcases Nat.lt_or_ge 8 (T.nbr v).card with l8 | l8
    · have e : (T.nbr v).card = 9 := le_antisymm v9 l8
      rw [e, show 9 - 4 = 5 from rfl, z9, Nat.cast_zero]
      exact st_nonneg (C _) v
    · have e : (T.nbr v).card = 8 := le_antisymm l8 l7
      rw [e, show 8 - 4 = 4 from rfl]
      exact (Nat.cast_le.mpr s8).trans (h8 T Y R g H v (by rw [e, n8]))
  show (f64 V.L (cd T v) : ℝ) ≤ _
  obtain ⟨r, hr, h⟩ := exL_iff (all_iff.mp cS _ (by omega : cd T v < 4))
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 : r.n = cd T v := Nat.eq_of_beq_eq_true h1
  have h2 : f64 V.L (cd T v) ≤ r.s := Nat.le_of_ble_eq_true h2
  exact (Nat.cast_le.mpr h2).trans (hS r hr T Y R g H v (by rw [ca, h1]))
end Tammes.Star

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
section
variable {nv : ℕ} {T : Atlas nv} {S RR r YS : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b t : ℕ} {P0 : ℕ → Prop}
variable {nf FL WL UL ET LN CC H EN m k : ℕ} {G : Gr} {Jj : Jc} {c0 : ℝ} {l : List ℕ} {J : List Nd} {Q : Pm} {U : Vl} {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}
/-- as `joint_ok`, for a triangulation with vertices of degree 3 that are known (`w`) and have the amount 0; no rings -/
theorem joint_ok3 {RH WH : ℕ} (O : GrOk G c0 m l J) (E : Rd S V) (Re : Bigg.Oct.Real T w V b P0 Hs φ) (ht : T.Sphere) (t0 : t = 8) (r9 : ∀ v, (w v = 0 → 4 ≤ (T.nbr v).card) ∧ (T.nbr v).card ≤ 9)
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (Hy : Hyp T c0 Y Rr g Q.q Q.e (Star.mark T)) (h0 : 0 ≤ c0) (e0 : Q.e = 0)
    (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 Rr g Q (fun _ => False) x u) (Pk : ∀ v, 4 ≤ (T.nbr v).card → (f64 U.L ((T.nbr v).card - 4) : ℝ) ≤ Star.st T (pcI T c0 Rr g Q fun y => y = v) v)
    (oS : Q.S = Jj.o * Jj.S) (oq : Q.q = Jj.o * Jj.q) (ob : Q.b = Jj.o * Jj.b) (hB : ds T (pc T c0 Rr g Q) ≤ 3 * Jj.B) {R s : ℕ}
    (h : joint U Jj RH WH t G nv S nf FL R EN WL UL ET s LN CC H k YS r RR = true)
    (r0 : r = 0) (y0 : ya YS 0 = 0) (y3 : ∀ i < nn S, 0 < dg S (i + 1) → dg S (i + 1) < 4 → ya YS (i + 1) = 0) : False := by
  have tt : t = 8 ∨ t = 9 := .inl t0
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
  have P := part_ok3 E Re (fun t8 => (hub9 t8).1) (fun t8 => (hub9 t8).2.1) (fun t8 => by rw [c9 t8]; omega)
    (fun v hv => ⟨(r9 v).1, reg v (φ 1) fun t8 => ⟨by rw [c9 t8]; norm_num, hv t8⟩⟩) ho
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
  have prr : ∀ i < r, prh U V YS RH (rr S RR i) = (rr S RR i).pr U V.lab 0 := fun i hi => if_neg fun c => by
    have a := (gd i hi).2 1 c.1
    have b := (gh c.2).2.2.2.1
    omega
  have rgE : rgh YS S RR r = [] := by unfold rgh; rw [if_pos y0, r0]; rfl
  have J1 : ∀ i, 1 ≤ i → i ≤ V.n → ya YS i = 0 ∨ 4 ≤ (T.nbr (φ i)).card := fun i i1 i2 => by
    have hV : h8 t V i = V.lab i := if_neg fun c => by omega
    by_cases l0 : V.lab i = 0
    · exact .inr (P.reg (φ i) fun j j1 j2 j3 e => j3 (by rw [P.inj j i j1 j2 i1 i2 e, hV, l0])).1
    · have d := P.deg i i1 i2 (by rw [hV]; exact l0)
      rw [hV] at d
      by_cases l4 : V.lab i < 4
      · have q := y3 (i - 1) (by rw [E.n]; omega)
        rw [Nat.sub_add_cancel i1, E.dg i i1 (by omega)] at q
        exact .inl (q (by omega) l4)
      · exact .inr (by omega)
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
  refine Cut.O8.joint3 P Hy h0 e0 hp Pk J1 hB O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => kn_le Re ht ⟨i1, i2⟩) oS oq ob (rg := rgh YS S RR r) (p := prh U V YS RH) rgE (fun A hA => by rw [rgE] at hA; cases hA) (k := k) (ys := ya YS)
    (fun i i1 i2 no => ?_) cn (e := ef (drt S FL 58 nf) EM CC) (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' j hj i0 i1 i2 hi => ?_)
    (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => ?_)
    (Hh := H - 13194139533312) hO (b := fun i => (jvb U t Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) - 281474976710656 * (Q.S : ℕ)) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (jub U Q.S S UL ET k : ℕ) - 281474976710656 * (Q.S : ℕ)) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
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
      rw [if_pos y0, y0, zero_mul, zero_add, e6]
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
end

section
open Tammes.Star (Geo Hyp bud_ok8 RowsT pcI)
open StarK (Vl Pm bud)
open Tammes.Bigg.Oct (NoCut)
/-- the parts of a cut JOINT that passes `cutT` -/
theorem cutT_ok {U : Vl} {Jj : Jc} {RH WH t N : ℕ} {G G' : Gr} {k : ℕ} {d : List ℕ} {S : ℕ} (h : cutJj U Jj RH WH t N G G' k d S = true) (h' : lone d S = true) :
    ∃ Gg, (Gg = G ∨ Gg = G') ∧ ∃ nf FL R EN WL UL ET s LN CC H m YS r RR, joint U Jj RH WH t Gg N S nf FL R EN WL UL ET s LN CC H m YS r RR = true
      ∧ r = 0 ∧ ya YS 0 = 0 ∧ ∀ i < nn S, 0 < dg S (i + 1) → dg S (i + 1) < 4 → ya YS (i + 1) = 0 := by
  rcases d with _ | ⟨nf, d⟩
  · cases h
  rcases d with _ | ⟨FL, d⟩
  · cases h
  rcases d with _ | ⟨R, d⟩
  · cases h
  rcases d with _ | ⟨EN, d⟩
  · cases h
  rcases d with _ | ⟨WL, d⟩
  · cases h
  rcases d with _ | ⟨UL, d⟩
  · cases h
  rcases d with _ | ⟨ET, d⟩
  · cases h
  rcases d with _ | ⟨s, d⟩
  · cases h
  rcases d with _ | ⟨LN, d⟩
  · cases h
  rcases d with _ | ⟨CC, d⟩
  · cases h
  rcases d with _ | ⟨H, d⟩
  · cases h
  rcases d with _ | ⟨m, d⟩
  · cases h
  rcases d with _ | ⟨YS, d⟩
  · cases h
  rcases d with _ | ⟨r, d⟩
  · cases h
  rcases d with _ | ⟨RR, d⟩
  · cases h
  have q : lone3 S YS r = true := h'
  unfold lone3 at q
  obtain ⟨q0, q⟩ := an_iff.mp q
  obtain ⟨q1, q⟩ := an_iff.mp q
  rw [force_eq] at q
  have q2 : ∀ i < nn S, 0 < dg S (i + 1) → dg S (i + 1) < 4 → ya YS (i + 1) = 0 := fun i hi p1 p2 => by
    have k := all_iff.mp q i hi
    simp only [force_eq] at k
    rcases oor_iff.mp k with k | k
    · have := blt_iff.mp k; simp only [Nat.add_eq] at this; omega
    · rcases oor_iff.mp k with k | k
      · have := beq_iff.mp k; simp only [Nat.add_eq] at this; omega
      · exact beq_iff.mp k
  cases k with
  | zero => exact ⟨G, .inl rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, beq_iff.mp q0, beq_iff.mp q1, q2⟩
  | succ k => exact ⟨G', .inr rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, beq_iff.mp q0, beq_iff.mp q1, q2⟩

variable {nv HT t : ℕ} {T : Atlas nv} {c0 : ℝ} {U : Vl} {Q : Pm} {Jj : Jc} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ} {h : Fin nv}
theorem nocutT (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsT c0 nv Q U) (C : JOf Q Jj) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (t0 : t = 8)
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8) (ht : T.Sphere)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) (σ : Fin nv → ℕ) (r9 : ∀ v, (σ v = 0 → 4 ≤ (T.nbr v).card) ∧ (T.nbr v).card ≤ 9) : NoCut (cutT (cutJ U Jj HT t nv G G')) T σ := by
  intro d w V φ Hs hK E Re
  obtain ⟨hl, hK⟩ := an_iff.mp hK
  rcases d with _ | ⟨k, e⟩
  · cases hl
  have hl : ite (Nat.blt k 3) true (force (Nat.shiftRight w 3) fun S => lone e S) = true := hl
  have hK : ite (Nat.blt k 3) (cutO t nv G G' (k :: e) w) (force (Nat.shiftRight w 3) fun S => force (codL S L29) fun c => force (StarK.f40 HT c) fun p => cutJj U Jj p c t nv G G' (Nat.sub k 3) e S) = true := hK
  rw [ite_eq] at hl hK
  simp only [force_eq] at hl hK
  split_ifs at hl hK
  · exact nocutO3 h0 h1 O O' (.inl t0) reg ht deg M s σ r9 _ w V φ Hs hK E Re
  · have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨hp, v⟩ := F1 T Y R g hy
    have b := bud_ok8 hy C.e deg n2 hB
    obtain ⟨Gg, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, m, YS, t', RR, hj, l1, l2, l3⟩ := cutT_ok hK hl
    rcases eg with rfl | rfl
    · exact joint_ok3 O (rd_ok E) Re ht t0 r9 reg deg hy h0 C.e hp (fun x x4 => v x x4 (r9 x).2) C.S C.q C.b b hj l1 l2 l3
    · exact joint_ok3 O' (rd_ok E) Re ht t0 r9 reg deg hy h0 C.e hp (fun x x4 => v x x4 (r9 x).2) C.S C.q C.b b hj l1 l2 l3

/-- **The tests ANGLE and JOINT with `cutT` never apply to a part of the triangulation of a hull, or of its mirror image**, for marks that contain every vertex of degree less than 4. -/
theorem nocutsT (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsT c0 nv Q U) (C : JOf Q Jj) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (t0 : t = 8) (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8) (σ : Fin nv → ℕ) (r9 : ∀ v, (σ v = 0 → 4 ≤ (T.nbr v).card) ∧ (T.nbr v).card ≤ 9) :
    NoCut (cutT (cutJ U Jj HT t nv G G')) T σ ∧ NoCut (cutT (cutJ U Jj HT t nv G G')) (Wide.flip T) σ := by
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  exact ⟨nocutT h0 h1 F1 C hB n2 O O' t0 reg H.sphere H.degsum H.toMetric s σ r9,
    nocutT (T := Wide.flip T) h0 h1 F1 C hB n2 O O' t0 (fun v u => reg v u) (Wide.flip_sphere H.sphere r.pure) H.degsum (e ▸ H.toMetric.flip r) s σ fun v => r9 v⟩
end
end Tammes.Big.C.L32.O.J
end
#print axioms Tammes.Star.rowsT
#print axioms Tammes.Big.C.L32.O.J.nocutsT
