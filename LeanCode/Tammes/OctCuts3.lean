import Tammes.OctCuts

/-! # The cut ANGLE in a search from a neighbour of a vertex of degree 3 is sound (worker E)

As Tammes/OctCuts.lean, but the vertices with a mark `σ v ≠ 0` may have any degree: every state knows them (`Real.big`), and the check needs degree at least 4 only for the vertices that are not
known. `nocutO3`, `found3K`: `Tammes.Bigg.Oct.found3` with cuts. Written by work/e/o29/oct/mkc3.py from Tammes/OctCuts.lean and OctEnd.lean. -/

noncomputable section
namespace Tammes.Big.C.L32.O
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt code)
open Tammes.Packed
open Tammes.Bigg (fld)
open Tammes.Cut (Part fc dl ve NN op com sd av av_neg Slot)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

section
variable {nv : ℕ} {T : Atlas nv} {S FL st nf : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {s : Fin nv → ℕ} {b t : ℕ}
theorem part_ok3 {P0 : ℕ → Prop} (E : Rd S V) (R : Bigg.Oct.Real T s V b P0 Hs φ) (n1 : 8 < t → 1 ≤ V.n) (l1 : 8 < t → V.lab 1 ≠ 0) (c8 : 8 < t → (T.nbr (φ 1)).card = t)
    (reg : ∀ v, (8 < t → v ≠ φ 1) → (s v = 0 → 4 ≤ (T.nbr v).card) ∧ (T.nbr v).card ≤ 8) (h : ordK S FL st nf = true) :
    Cut.O8.Part T V.n φ (Fs S FL st nf) (h8 t V) V.q := by
  have P := pre_ok E R h
  have fr : ∀ v, Cut.Free V.n φ (h8 t V) v ↔ Cut.Free V.n φ V.lab v := fun v =>
    ⟨fun k i i1 i2 i3 => k i i1 i2 fun e => i3 ((h8_iff l1 i).mp e), fun k i i1 i2 i3 => k i i1 i2 fun e => i3 ((h8_iff l1 i).mpr e)⟩
  have rf : ∀ v, Cut.Free V.n φ (h8 t V) v → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := fun v hv => by
    have k := reg v fun t8 e => hv 1 le_rfl (n1 t8) (fun k => l1 t8 ((h8_iff l1 1).mp k)) e.symm
    refine ⟨k.1 ?_, k.2⟩
    by_contra q
    obtain ⟨x, ix, e, l, -⟩ := R.big v (.inr q)
    exact hv x ix.1 ix.2 (fun z => l ((h8_iff l1 x).mp z)) e
  have dgF : ∀ v, Cut.Free V.n φ V.lab v → Bigg.Oct.deg T v = (T.nbr v).card := fun v hv => min_eq_left (rf v ((fr v).mpr hv)).2
  refine ⟨P.inj, P.nd, P.lt, P.lab, P.tri, fun i i1 i2 h0 => ?_, rf, fun j j4 j7 => ?_⟩
  · unfold h8 at h0 ⊢
    split_ifs at h0 ⊢ with c
    · rw [c.1]; exact c8 c.2
    · have := reg (φ i) fun t8 e => c ⟨R.map.inj i 1 ⟨i1, i2⟩ ⟨le_rfl, n1 t8⟩ e, t8⟩
      rw [R.lab i ⟨i1, i2⟩ h0]; exact (min_eq_left this.2).symm
  · have q := R.q j j4 j7
    have n : Bigg.Oct.num T j = (univ.filter fun v => Bigg.Oct.deg T v = j).card := by unfold Bigg.Oct.num; rfl
    rw [n] at q
    have im : ((Icc 1 V.n).filter (V.lab · = j)).card = (((Icc 1 V.n).filter (V.lab · = j)).image φ).card := (card_image_of_injOn fun x hx y hy e => by
      have hx := mem_Icc.mp (mem_filter.mp hx).1
      have hy := mem_Icc.mp (mem_filter.mp hy).1
      exact R.map.inj x y hx hy e).symm
    have sp : (univ.filter fun v => Bigg.Oct.deg T v = j) = (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ (h8 t V) v) ∪ ((Icc 1 V.n).filter (V.lab · = j)).image φ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_Icc]
      constructor
      · intro hv
        by_cases c : Cut.Free V.n φ V.lab v
        · exact Or.inl ⟨by rw [← dgF v c]; exact hv, (fr v).mpr c⟩
        · unfold Cut.Free at c
          push Not at c
          obtain ⟨i, i1, i2, i3, i4⟩ := c
          exact Or.inr ⟨i, ⟨⟨i1, i2⟩, by rw [R.lab i ⟨i1, i2⟩ i3, i4, hv]⟩, i4⟩
      · rintro (k | ⟨i, ⟨⟨i1, i2⟩, i3⟩, i4⟩)
        · rw [dgF v ((fr v).mp k.2)]; exact k.1
        · rw [← i4, ← R.lab i ⟨i1, i2⟩ (by omega), i3]
    have dj : Disjoint (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ (h8 t V) v) (((Icc 1 V.n).filter (V.lab · = j)).image φ) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨i, hi, e⟩ := mem_image.mp hv'
      obtain ⟨hi, k⟩ := mem_filter.mp hi
      have hi := mem_Icc.mp hi
      exact ((fr v).mp (mem_filter.mp hv).2.2) i hi.1 hi.2 (by omega) e
    rw [sp, card_union_of_disjoint dj, ← im] at q
    omega
end

section
variable {nv : ℕ} {T : Atlas nv} {S nf FL WL UL ET LN CC H : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b t : ℕ} {P0 : ℕ → Prop}
theorem angle_asm3 (O : GrOk G c0 m l J) (E : Rd S V) (Re : Bigg.Oct.Real T w V b P0 Hs φ) (ht : T.Sphere) (tt : t = 8 ∨ t = 9) (r9 : ∀ v, (w v = 0 → 4 ≤ (T.nbr v).card) ∧ (T.nbr v).card ≤ 9) (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {EM : ℕ} (s : ℕ) (ho : ordK S FL 58 nf = true) (hub : 8 < t → 1 ≤ V.n ∧ V.lab 1 ≠ 0 ∧ bt (cnt S FL 58 nf) 1 = 9)
    (hf : ∀ i < nf, face G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1)
      (drt S FL 58 nf) EM CC WL (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = true)
    (hout : out G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1) LN s CC H = true)
    (hu : V.n < nv → ∀ j < 5, qu S j ≠ 0 → slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463) = true)
    (hv : ∀ i < V.n, vok t G S (cnt S FL 58 nf) WL LN s (i + 1) = true) (hn : nf + 4 ≤ 2 * nv)
    (hfin : ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + (H * (2 * nv - (nf + 4)) + (sm5 (fun j => Nat.mul (qu S j) (et ET j))
        + (∑ i ∈ range V.n, vb t S (cnt S FL 58 nf) WL ET (i + 1) + ((nv - V.n) * ub S UL ET + tp (∑ i ∈ range V.n, wt WL (i + 1))))))
      < 70368744177664 * nf + (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm5 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))) : False := by
  have n31 := E.n28
  have rg := ht.toRegular
  have P1 := pre_ok E Re ho
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok E P1 rg (fun v => (r9 v).2) x1 x2
  have c9 : 8 < t → (T.nbr (φ 1)).card = 9 := fun t8 => by
    obtain ⟨a, -, c⟩ := hub t8
    have := fc_le8 P1 rg le_rfl a
    rw [← fcv 1 le_rfl a, c] at this
    exact le_antisymm (r9 _).2 this
  have P := part_ok3 E Re (fun t8 => (hub t8).1) (fun t8 => (hub t8).2.1) (fun t8 => by rw [c9 t8]; omega)
    (fun v hv => ⟨(r9 v).1, reg v (φ 1) fun t8 => ⟨by rw [c9 t8]; norm_num, hv t8⟩⟩) ho
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => face_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, 1 ≤ x ∧ x ≤ 32 → 1 ≤ y ∧ y ≤ 32 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok E P1 hx.1 hx.2 hy.1 hy.2
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ (1 ≤ x ∧ x ≤ 32) ∧ (1 ≤ y ∧ y ≤ 32) := fun {x y} hp => by
    have i := P.ids hp
    refine ⟨fun e => ?_, by omega, by omega⟩
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    have t := P.tri f hf'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with k | k | k
    · exact ht.toRegular.ne t.a.edge (by rw [← k.1, ← k.2, e])
    · exact ht.toRegular.ne t.b.edge (by rw [← k.1, ← k.2, e])
    · exact ht.toRegular.ne t.c.edge (by rw [← k.1, ← k.2, e])
  -- from the smaller to the larger label the sign of the multiplier is tested
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o := ord_facts ho hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dh_ok (t := t) E x1 (by omega)) (fcv x x1 x2) (E.kn x x1 x2)
    (by have := hv (x - 1) (by omega); rwa [Nat.sub_add_cancel x1] at this)
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vb_ok (WL := WL) (ET := ET) (dh_ok (t := t) E x1 (by omega)) (fcv x x1 x2) (E.kn x x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 8 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [E.qu _ (by omega), Nat.sub_add_cancel j4]
  refine Cut.O8.angle P ht.toRegular M sp h0 h1 O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => kn_le Re ht ⟨i1, i2⟩) cn (e := ef (drt S FL 58 nf) EM CC)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' k hk i0 i1 i2 hi => ?_) (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => slot_ok O hL (hu nN (j - 4) (by omega) (by rw [quv j j4 j7]; exact q0)))
    (H := H - 13194139533312) hO (b := fun i => (vb t S (cnt S FL 58 nf) WL ET i : ℕ) - 281474976710656) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (ub S UL ET : ℕ) - 281474976710656) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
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
    rw [mfe i hi']
    exact (F1 i hi').2.2 _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk) i0 i1 i2 hi
  · rcases VO i i1 i2 with k | k
    · exact absurd k no
    · exact slot_ok O hL k.1
  · have fl : fc (Fs S FL 58 nf) i ≤ h8 t V i := by
      rcases VO i i1 i2 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 : h8 t V i ≤ 9 := by have := E.lab i i1 (by omega); unfold h8; split_ifs <;> omega
    have v := tl_val (L := lm WL i) (b := 64) (by omega : h8 t V i - fc (Fs S FL 58 nf) i ≤ 64)
    rw [(VB i i1 i2).1 li, v]; push_cast [Nat.cast_sub fl]; linarith
  · have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 with k | k
      · exact absurd li k.1
      · have := k.2.2 li (j - 4) (by omega) q0' (by omega); omega
    have u := (VB i i1 i2).2 li (j - 4) (by omega) q0' (by omega)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm WL i) (b := 96) (by omega : j - fc (Fs S FL 58 nf) i ≤ 96)
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
  · have := tp_ok (wt UL (j - 4))
    push_cast; linarith
  · have u := ub_ok (S := S) (UL := UL) (ET := ET) (by omega : j - 4 < 5) (by rw [quv j j4 j7]; exact q0)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm UL (j - 4)) (b := 96) (by omega : j ≤ 96)
    zify at u
    rw [v] at u
    push_cast at u
    linarith
  · have a := tp_ok (∑ i ∈ range V.n, wt WL (i + 1))
    have e : ∑ i ∈ Icc 1 V.n, ((-(wt WL i : ℤ) : ℤ) : ℝ) = -((∑ i ∈ range V.n, wt WL (i + 1) : ℕ) : ℝ) := by
      have := sum_shift V.n fun i => -(wt WL i : ℤ)
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this ⊢
      rw [this, sum_neg_distrib]
    rw [e]; push_cast at a ⊢; linarith
  · have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf := by
      rw [sum_Fs S FL 58 nf (fun i _ => (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664) mf mfe, sum_sub_distrib]
      push_cast; simp; ring
    have e2 : ((Fs S FL 58 nf).length : ℤ) = nf := by unfold Fs; simp
    have e3 : ∑ i ∈ Icc 1 V.n, (((vb t S (cnt S FL 58 nf) WL ET i : ℕ) : ℤ) - 281474976710656) = ((∑ i ∈ range V.n, vb t S (cnt S FL 58 nf) WL ET (i + 1) : ℕ) : ℤ) - 281474976710656 * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 8, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm5 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm5 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 8 : Finset ℕ) = {4, 5, 6, 7, 8} from rfl, sm5_eq, sm5_eq, E.qu 0 (by norm_num), E.qu 1 (by norm_num), E.qu 2 (by norm_num), E.qu 3 (by norm_num), E.qu 4 (by norm_num)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    rw [e1, e2, e3, e4]
    obtain ⟨u, rfl⟩ : ∃ u, u = nv - V.n := ⟨_, rfl⟩
    obtain ⟨t, ht'⟩ : ∃ t, t = 2 * nv - (nf + 4) := ⟨_, rfl⟩
    have t1 : (t : ℤ) = 2 * nv - 4 - nf := by omega
    have u1 : ((nv - V.n : ℕ) : ℤ) = nv - V.n := by omega
    rw [← ht'] at hfin
    rw [← t1, ← u1]
    generalize nv - V.n = u at *
    zify at hfin
    push_cast at hfin ⊢
    nlinarith [hfin]

end

section
variable {nv : ℕ} {T : Atlas nv} {S nf FL WL UL ET LN CC H : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b t : ℕ} {P0 : ℕ → Prop}
theorem angle_ok3 (O : GrOk G c0 m l J) (E : Rd S V) (Re : Bigg.Oct.Real T w V b P0 Hs φ) (ht : T.Sphere) (tt : t = 8 ∨ t = 9) (r9 : ∀ v, (w v = 0 → 4 ≤ (T.nbr v).card) ∧ (T.nbr v).card ≤ 9) (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {R EN s : ℕ}
    (h : angle t G nv S nf FL R EN WL UL ET s LN CC H = true) : False := by
  unfold angle at h
  rw [force_eq] at h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2, E.n] at h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨hub, h⟩ := an_iff.mp h
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have h := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at h
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  refine angle_asm3 O E Re ht tt r9 reg deg M sp h0 h1 s ho (fun t8 => ?_) hf hout (fun nN j hj q0 => ?_) (all_iff.mp hv) (ble_iff.mp hn) h
  · rcases oor_iff.mp hub with k | k
    · have := beq_iff.mp k; omega
    · obtain ⟨a, k⟩ := an_iff.mp k
      obtain ⟨b, c⟩ := an_iff.mp k
      have a := blt_iff.mp a
      have b := blt_iff.mp b
      rw [E.dg 1 le_rfl (by norm_num)] at b
      exact ⟨a, by omega, beq_iff.mp c⟩
  · rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (five_iff.mp k j hj) with k | k
      · exact absurd (beq_iff.mp k) q0
      · exact k

end

section
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {G G' : Gr} {m m' t : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ}
theorem nocutO3 (h0 : 0 ≤ c0) (h1 : c0 < 1) (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (tt : t = 8 ∨ t = 9) 
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8) (ht : T.Sphere) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y)
    (σ : Fin nv → ℕ) (r9 : ∀ v, (σ v = 0 → 4 ≤ (T.nbr v).card) ∧ (T.nbr v).card ≤ 9) : Bigg.Oct.NoCut (cutO t nv G G') T σ := by
  intro d w V φ Hs hK E Re
  obtain ⟨Gg, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, h⟩ := cutO_ok hK
  rcases eg with rfl | rfl
  · exact angle_ok3 O (rd_ok E) Re ht tt r9 reg deg M s h0 h1 h
  · exact angle_ok3 O' (rd_ok E) Re ht tt r9 reg deg M s h0 h1 h

end
end Tammes.Big.C.L32.O

namespace Tammes.Bigg.Oct
open Finset
open Hull27 Hull27.Atlas CertK
open Tammes.Bigg (JC colF codJ facesF fld fl_eq)
open Tammes.Bigg.W (faceF_eq GoodC pt perm_ok fin_val faces_ok facesM_ok darts_ok len_dec nodup_darts)
open Tammes.Big (K8)
open Tammes.Wide (lb symQ qf and_iff fc cn)
open scoped Classical
variable {nv : ℕ} [NeZero nv] {T : Atlas nv} {h : Fin nv} {HC : ℕ → ℕ} {nH Q VN n4 n5 n6 n7 n8 : ℕ} {V : ℕ → ℤ}

theorem found3K {z : Fin nv} {K : List ℕ → ℕ → Bool} {N : List ℕ} {R : List (List ℕ)} (good : GoodC nv HC nH) (n32 : nv ≤ 32) (n4' : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ))
    (pr : Prices4 T V (gM4 Q)) (cl3 : Shuts nv (JC nv Q VN HC nH) K N R) (nc : ∀ s : Fin nv → ℕ, s z ≠ 0 → NoCut K T s ∧ NoCut K (Wide.flip T) s)
    (sph : T.Sphere) (conn : Linked (relation T) (support (relation T)))
    (cl : ∀ x u y, x ≠ h → u ≠ h → y ≠ h → T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (hz : T.edge h z) (reg : ∀ v, v ≠ z → 4 ≤ (T.nbr v).card) (reg' : ∀ v, (T.nbr v).card ≤ 8)
    (n : ∀ k, 4 ≤ k → k ≤ 8 → (univ.filter fun v => (T.nbr v).card = k).card = N.getD (k - 4) 0)
    (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ Wide.imgs r) : ∃ l ∈ codesB nv HC 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  have ne : h ≠ z := sph.toRegular.ne hz
  let s : Fin nv → ℕ := fun v => if v = h then 2 else if v = z then 1 else 0
  have sh : s h = 2 := if_pos rfl
  have sz : s z = 1 := by show (if z = h then 2 else if z = z then 1 else 0) = 1; rw [if_neg ne.symm, if_pos rfl]
  have s0 : ∀ v, v ≠ h → v ≠ z → s v = 0 := fun v a b => by show (if v = h then 2 else if v = z then 1 else 0) = 0; rw [if_neg a, if_neg b]
  have nh : ∀ v, s v < 2 → v ≠ h := fun v k e => by rw [e, sh] at k; omega
  have X : Ctx T s := ⟨sph, sph.toRegular.pure, fun x u y a b c => cl x u y (nh x a) (nh u b) (nh y c), conn, fun v hv => by
    have := reg v fun e => by rw [e, sz] at hv; omega
    show 4 ≤ min _ 8; omega, n32⟩
  have lone : Lone T s h := ⟨fun v hv => by have := reg' v; omega, fun v hv => by
      by_contra k
      by_cases e : v = z
      · rw [e, sz] at hv; omega
      · rw [s0 v k e] at hv; omega, fun v hv => by
      by_cases k : v = h
      · rw [k, sh] at hv; omega
      by_cases e : v = z
      · rw [e]; exact hz
      · rw [s0 v k e] at hv; omega, reg h ne⟩
  refine foundSK (nc s (by rw [sz]; exact one_ne_zero)) good n32 n4' sy hV pr cl3 X lone (fun k h4 h8 => ?_) dt g
  have e : num T k = N.getD (k - 4) 0 := by
    rw [← n k h4 h8]; unfold num
    exact congrArg card (filter_congr fun v _ => by rw [deg_low (reg' v)])
  rw [e]; rfl

end Tammes.Bigg.Oct
end
#print axioms Tammes.Big.C.L32.O.nocutO3
#print axioms Tammes.Bigg.Oct.found3K
