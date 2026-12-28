import Tammes.SlimAng
import Tammes.SlimHubF
import Tammes.SlimHubA
import Tammes.JointOk8H

/-! # The checks from a vertex of degree 8 with all known faces at once are sound (worker E)

`angle8S_ok`, `joint8hS_ok`: the statements of `angle_ok8` (Tammes/BigCutAng8.lean, worker C) and `joint_ok8h` (Tammes/JointOk8H.lean) for `angle8S` and `joint8hS`. The proofs are the same; only the part for
the known faces is new (`Sl.faces_ok` of worker A and `Slg.facesT_ok`). Written by work/e/o29/slim/mk2.py. -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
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

section part
variable {S FL st nf : ℕ}
theorem pre_ok' {P0 : ℕ → Prop} (E : Enc S V) (R : Wide.Real T s V b P0 Hs φ) (h : ∀ i < nf, (fac S FL st i).1 < (fac S FL st i).2.1 ∧ (fac S FL st i).1 < (fac S FL st i).2.2) (h' : ∀ i < nf, ∀ j < nf, cd FL st i = cd FL st j → i = j) : Cut.H8.Pre T V.n φ (Fs S FL st nf) := by
  refine ⟨fun x y a b c d => R.map.inj x y ⟨a, b⟩ ⟨c, d⟩, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have e1 : cd FL st i % 32 = cd FL st j % 32 := congrArg Prod.fst e
    have e2 : cd FL st i / 32 = cd FL st j / 32 := congrArg (fun p => p.2.1) e
    exact h' i hi j hj (by omega)
  · have := fac_ok' E R.map h hf; exact ⟨this.1, this.2.1⟩
  · obtain ⟨-, -, -, -, a, b, c⟩ := fac_ok' E R.map h hf; exact ⟨a.1, b.2, c.2⟩
  · obtain ⟨-, -, e, nz, a, b, c⟩ := fac_ok' E R.map h hf
    have t1 : V.τ f.1 f.2.1 ≠ 0 := e ▸ nz
    have r1 := R.map.rot _ _ t1
    rw [← e] at r1
    have t2 : V.τ f.2.1 f.2.2 ≠ 0 := by rw [r1]; have := a.1; omega
    have r2 := R.map.rot _ _ t2
    rw [r1] at r2
    have t3 : V.τ f.2.2 f.1 ≠ 0 := by rw [r2]; have := b.1; omega
    have m1 := R.map.edge _ _ t1
    have m2 := R.map.edge _ _ t2
    have m3 := R.map.edge _ _ t3
    rw [← e] at m1
    rw [r1] at m2
    rw [r2] at m3
    exact ⟨⟨m1.1, m1.2⟩, ⟨m2.1, m2.2⟩, ⟨m3.1, m3.2⟩⟩
theorem part_ok8' {P0 : ℕ → Prop} (E : Enc S V) (R : Wide.Real T s V b P0 Hs φ) (n1 : 1 ≤ V.n) (l1 : V.lab 1 ≠ 0) (c8 : (T.nbr (φ 1)).card = 8)
    (reg : ∀ v, v ≠ φ 1 → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (h : ∀ i < nf, (fac S FL st i).1 < (fac S FL st i).2.1 ∧ (fac S FL st i).1 < (fac S FL st i).2.2) (h' : ∀ i < nf, ∀ j < nf, cd FL st i = cd FL st j → i = j) :
    Cut.H8.Part T V.n φ (Fs S FL st nf) (h8 V) V.q := by
  have P := pre_ok' E R h h'
  have fr : ∀ v, Cut.Free V.n φ (h8 V) v ↔ Cut.Free V.n φ V.lab v := fun v =>
    ⟨fun k i i1 i2 i3 => k i i1 i2 fun e => i3 ((h8_iff l1 i).mp e), fun k i i1 i2 i3 => k i i1 i2 fun e => i3 ((h8_iff l1 i).mpr e)⟩
  have rf : ∀ v, Cut.Free V.n φ (h8 V) v → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v hv => reg v fun e => hv 1 le_rfl n1 (fun k => l1 ((h8_iff l1 1).mp k)) e.symm
  have dgF : ∀ v, Cut.Free V.n φ V.lab v → Wide.deg T v = (T.nbr v).card := fun v hv => min_eq_left (rf v ((fr v).mpr hv)).2
  refine ⟨P.inj, P.nd, P.lt, P.lab, P.tri, fun i i1 i2 h0 => ?_, rf, fun j j4 j7 => ?_⟩
  · unfold h8 at h0 ⊢
    split_ifs at h0 ⊢ with c
    · subst c; exact c8
    · have := reg (φ i) fun e => c (R.map.inj i 1 ⟨i1, i2⟩ ⟨le_rfl, n1⟩ e)
      rw [R.lab i ⟨i1, i2⟩ h0]; exact (min_eq_left this.2).symm
  · have q := R.q j j4 j7
    have n : Wide.num T j = (univ.filter fun v => Wide.deg T v = j).card := by unfold Wide.num; rfl
    rw [n] at q
    have im : ((Icc 1 V.n).filter (V.lab · = j)).card = (((Icc 1 V.n).filter (V.lab · = j)).image φ).card := (card_image_of_injOn fun x hx y hy e => by
      have hx := mem_Icc.mp (mem_filter.mp hx).1
      have hy := mem_Icc.mp (mem_filter.mp hy).1
      exact R.map.inj x y hx hy e).symm
    have sp : (univ.filter fun v => Wide.deg T v = j) = (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ (h8 V) v) ∪ ((Icc 1 V.n).filter (V.lab · = j)).image φ := by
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
    have dj : Disjoint (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ (h8 V) v) (((Icc 1 V.n).filter (V.lab · = j)).image φ) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨i, hi, e⟩ := mem_image.mp hv'
      obtain ⟨hi, k⟩ := mem_filter.mp hi
      have hi := mem_Icc.mp hi
      exact ((fr v).mp (mem_filter.mp hv).2.2) i hi.1 hi.2 (by omega) e
    rw [sp, card_union_of_disjoint dj, ← im] at q
    omega
end part

/-! ## The rings: those of the state, and the label 1 with its neighbours -/
def rh (YS S RR r i : ℕ) : Row := if i < r then rr S RR i else hb YS
theorem rh_lt {i : ℕ} (h : i < r) : rh YS S RR r i = rr S RR i := if_pos h
theorem rh_r : rh YS S RR r r = hb YS := if_neg (lt_irrefl r)
theorem HV_eq : Sl.HV = packSum 64 32 fun x => if x ∈ (1 :: L29) then 2 ^ 46 else 0 := by unfold packSum; decide +kernel
/-- the table of the vertices with the bits of the last ring -/
theorem rh_vt {WL : ℕ} (g32 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32) :
    Nat.add (Sl.vtab Sl.Q S WL YS r RR) (Nat.shiftLeft Sl.HV r) = packSum 64 32 (Slg.vx (rh YS S RR r) WL YS (r + 1)) := by
  rw [Sl.vtab_eq g32, HV_eq]
  show _ + _ <<< r = _
  rw [Nat.shiftLeft_eq, mul_comm, ← packSum_mul, ← packSum_add]
  refine packSum_congr _ _ fun x _ => ?_
  have e : Slg.rgx (rh YS S RR r) (r + 1) x = Sl.rgx S RR r x + (if x ∈ (1 :: L29) then 1 else 0) * 2 ^ r := by
    unfold Slg.rgx Sl.rgx packSum
    rw [sum_range_succ]
    beta_reduce
    rw [rh_r, one_mul]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by rw [rh_lt (mem_range.mp hi)]) rfl
  unfold Sl.vx Slg.vx
  rw [e]
  split_ifs <;> ring
/-- the amounts of the rings -/
theorem rh_am (r7 : r ≤ 7) (h : RR < 2 ^ (32 * r)) : ∀ i < r + 1,
    Nat.land (Nat.shiftRight (Nat.add RR (Nat.shiftLeft (Nat.mul 1024 (ya YS 0)) (Nat.mul 32 r))) (Nat.add (Nat.mul 32 i) 10)) 65535 = (rh YS S RR r i).amt % 65536 := by
  intro i hi
  show ((RR + (1024 * ya YS 0) <<< (32 * r)) >>> (32 * i + 10)) &&& (2 ^ 16 - 1) = _
  rw [Nat.shiftLeft_eq]
  by_cases c : i < r
  · rw [rh_lt c, ← Sl.cut_fd (n := 32 * r) (by omega), Nat.add_mul_mod_self_right, Sl.cut_fd (n := 32 * r) (by omega)]
    have am : (RR >>> (32 * i + 10)) &&& (2 ^ 16 - 1) = (ri S RR i).1 := by
      unfold ri rng; simp only [force_eq]
      show _ = (((RR >>> (32 * i)) &&& (2 ^ 32 - 1)) >>> 10) &&& (2 ^ 16 - 1)
      refine Nat.eq_of_testBit_eq fun j => ?_
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      by_cases c : j < 16
      · rw [show 32 * i + (10 + j) = 32 * i + 10 + j by ring]; simp [c, show 10 + j < 32 by omega]
      · simp [c]
    rw [am]; exact (Nat.mod_eq_of_lt (amt16 S RR i)).symm
  · have e : i = r := by omega
    subst e
    rw [rh_r, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, zero_add,
      show 1024 * ya YS 0 / 2 ^ 10 = ya YS 0 by omega]; rfl
theorem rh_sum (D : Row → Prop) : Slg.rsum (rh YS S RR r) (r + 1) D = chg (rgh YS S RR r) D := by
  have a : chg (rgh YS S RR r) D = (if D (hb YS) then ya YS 0 else 0) + ∑ i ∈ range r, lnr S RR D i := congrArg ((if D (hb YS) then ya YS 0 else 0) + ·) (sum_rgs _)
  unfold Slg.rsum
  rw [a, sum_range_succ, add_comm]
  congr 1
  · unfold Slg.lnr; rw [rh_r, show (hb YS).amt % 65536 = ya YS 0 from Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ya_lt YS 0))]
  · refine sum_congr rfl fun i hi => ?_
    unfold Slg.lnr lnr; rw [rh_lt (mem_range.mp hi), show (rr S RR i).amt % 65536 = (ri S RR i).1 from Nat.mod_eq_of_lt (amt16 S RR i)]
theorem rh_fF (x y z : ℕ) : Slg.fF (rh YS S RR r) YS (r + 1) x y z = ldF (ya YS) (rgh YS S RR r) (x, y, z) := by
  unfold Slg.fF ldF
  rw [rh_sum, show (fun R : Row => (x ∈ R.marks ∨ y ∈ R.marks) ∨ z ∈ R.marks) = fun R => x ∈ R.marks ∨ y ∈ R.marks ∨ z ∈ R.marks by funext R; exact propext or_assoc]
theorem rh_fE (x y : ℕ) : ya YS x + ya YS y + Slg.rsum (rh YS S RR r) (r + 1) (fun R => x ∈ R.marks ∨ y ∈ R.marks) = ldE (ya YS) (rgh YS S RR r) x y := by
  unfold ldE; rw [rh_sum]

section angle
variable {S nf FL WL UL ET LN CC H : ℕ}
  {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ} {G : Gr} {c0 : ℝ} {m : ℕ} {l : List ℕ} {J : List Nd}

theorem angle_asm8S (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (r8 : ∀ v, (T.nbr v).card ≤ 8) (reg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {EM : ℕ} (s : ℕ)
    (o1 : ∀ i < nf, (fac S FL 58 i).1 < (fac S FL 58 i).2.1 ∧ (fac S FL 58 i).1 < (fac S FL 58 i).2.2) (o2 : ∀ i < nf, ∀ j < nf, cd FL 58 i = cd FL 58 j → i = j)
    (F1 : ∀ i < nf, NN (ef (drt S FL 58 nf) EM CC (fac S FL 58 i).1 (fac S FL 58 i).2.1) ∧ ((fac S FL 58 i).2.1 < (fac S FL 58 i).2.2 → NN (ef (drt S FL 58 nf) EM CC (fac S FL 58 i).2.1 (fac S FL 58 i).2.2)) ∧
      ∀ r ∈ l, ∀ i0 i1 i2, i0 + i1 + i2 = m →
        ndv4 r i0 (sd (fun v => -(wt WL v : ℤ)) (ef (drt S FL 58 nf) EM CC) (fac S FL 58 i).1 (fac S FL 58 i).2.1) + ndv4 r i1 (sd (fun v => -(wt WL v : ℤ)) (ef (drt S FL 58 nf) EM CC) (fac S FL 58 i).2.1 (fac S FL 58 i).2.2)
          + ndv4 r i2 (sd (fun v => -(wt WL v : ℤ)) (ef (drt S FL 58 nf) EM CC) (fac S FL 58 i).2.2 (fac S FL 58 i).1) ≤ (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664)
    (hout : out G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1) LN s CC H = true)
    (hu : V.n < nv → ∀ j < 4, qu S j ≠ 0 → slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463) = true)
    (n1 : 1 ≤ V.n) (d1 : dg S 1 ≠ 0) (c1 : bt (cnt S FL 58 nf) 1 = 8) (hv : ∀ i < V.n, i ≠ 0 → vok G S (cnt S FL 58 nf) WL LN s (i + 1) = true) (hn : nf + 4 ≤ 2 * nv)
    (hfin : ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + (H * (2 * nv - (nf + 4)) + (sm4 (fun j => Nat.mul (qu S j) (et ET j))
        + (∑ i ∈ range V.n, vb S (cnt S FL 58 nf) WL ET (i + 1) + ((nv - V.n) * ub S UL ET + tp (∑ i ∈ range V.n, wt WL (i + 1))))))
      < 70368744177664 * nf + (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm4 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))) : False := by
  have n31 := E.n28
  have P0' := pre_ok' E Re o1 o2
  have l1 : V.lab 1 ≠ 0 := by rw [← dg_ok E le_rfl (by omega)]; exact d1
  have c8 : (T.nbr (φ 1)).card = 8 := by
    have a := fc_le8 P0' ht.toRegular le_rfl n1
    rw [← cnt_ok8 E P0' ht.toRegular r8 le_rfl n1, c1] at a
    exact le_antisymm (r8 _) a
  have P := part_ok8' E Re n1 l1 c8 (fun v hv => reg v _ c8 hv) o1 o2
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj' o2 h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have bits : ∀ {x y : ℕ}, x ≤ 31 → y ≤ 31 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok8 E P0' hx hy
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ x ≤ 31 ∧ y ≤ 31 := fun {x y} hp => by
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
    have o := o1 i hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok8 E P0' ht.toRegular r8 x1 x2
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) (x3 : x ≠ 1) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
    (by have := hv (x - 1) (by omega) (by omega); rwa [Nat.sub_add_cancel x1] at this)
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vb_ok (WL := WL) (ET := ET) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 7 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [qu_ok E (by omega), Nat.sub_add_cancel j4]
  have f1 : fc (Fs S FL 58 nf) 1 = 8 := by rw [← fcv 1 le_rfl n1, c1]
  have e1 : h8 V 1 = 8 := if_pos rfl
  have ne : ∀ {i}, i ≠ 1 → h8 V i = V.lab i := fun k => if_neg k
  refine Cut.H8.angle P ht.toRegular M sp h0 h1 O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => (Re.kn_le ht ⟨i1, i2⟩).trans (min_le_left _ _)) cn (e := ef (drt S FL 58 nf) EM CC)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' k hk i0 i1 i2 hi => ?_) (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => slot_ok O hL (hu nN (j - 4) (by omega) (by rw [quv j j4 j7]; exact q0)))
    (H := H - 13194139533312) hO (b := fun i => (vb S (cnt S FL 58 nf) WL ET i : ℕ) - 281474976710656) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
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
  · have x3 : i ≠ 1 := fun e => no (by subst e; exact ⟨by rw [e1]; decide, by rw [f1, e1]⟩)
    rcases VO i i1 i2 x3 with k | k
    · exact absurd k (ne x3 ▸ no)
    · exact slot_ok O hL k.1
  · by_cases x3 : i = 1
    · subst x3
      have l7 := lab_le E le_rfl (by omega : 1 ≤ 31)
      have v := (VB 1 le_rfl n1).1 l1
      rw [f1, Nat.sub_eq_zero_of_le (by omega : V.lab 1 ≤ 8)] at v
      have v2 := tl_val (L := lm WL 1) (b := 64) (Nat.zero_le _)
      rw [f1, e1, v, v2]; push_cast; linarith
    rw [ne x3] at li ⊢
    have fl : fc (Fs S FL 58 nf) i ≤ V.lab i := by
      rcases VO i i1 i2 x3 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 := lab_le E i1 (by omega : i ≤ 31)
    have v := tl_val (L := lm WL i) (b := 64) (by omega : V.lab i - fc (Fs S FL 58 nf) i ≤ 64)
    rw [(VB i i1 i2).1 li, v]; push_cast [Nat.cast_sub fl]; linarith
  · have x3 : i ≠ 1 := fun e => by subst e; rw [e1] at li; omega
    rw [ne x3] at li
    have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 x3 with k | k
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
  · have u := ub_ok (S := S) (UL := UL) (ET := ET) (by omega : j - 4 < 4) (by rw [quv j j4 j7]; exact q0)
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
    have e3 : ∑ i ∈ Icc 1 V.n, (((vb S (cnt S FL 58 nf) WL ET i : ℕ) : ℤ) - 281474976710656) = ((∑ i ∈ range V.n, vb S (cnt S FL 58 nf) WL ET (i + 1) : ℕ) : ℤ) - 281474976710656 * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 7, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm4 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm4 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl, sm4_eq, sm4_eq, qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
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

/-- **ANGLE with all known faces at once is sound**: the statement of `angle_ok8` for `angle8S` -/
theorem angle8S_ok {gl : ℕ} (g3 : 3 ≤ gl) {B : List (List ℕ)} {T0 : List Sl.T8} (hBl : B.flatten = l) (hL0 : ∀ L ∈ B, L.length ≤ gl) (hR : T0.length = B.length)
    (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (r8 : ∀ v, (T.nbr v).card ≤ 8) (reg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {R EN s : ℕ}
    (h : Sl.angle8S gl (Sl.core (Sl.tabs m B) T0) Sl.Q G nv S nf FL R EN WL UL ET s LN CC H = true) : False := by
  unfold Sl.angle8S at h
  rw [force_eq, nn_ok E] at h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have hn : nf + 4 ≤ 2 * nv := ble_iff.mp hn
  obtain ⟨o1, o2, h, EM, F1⟩ := Sl.faces_ok (K := 0) g3 O.sl hBl hL0 hR (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℕ) ≤ 8) (by norm_num) (fun i hi => absurd hi (by omega)) h
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2] at h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨h1', h⟩ := an_iff.mp h
  obtain ⟨n1, h1'⟩ := an_iff.mp h1'
  obtain ⟨d1, c1⟩ := an_iff.mp h1'
  obtain ⟨hv, h⟩ := an_iff.mp h
  have h := blt_iff.mp h
  rw [sm_eq, sm_eq] at h
  refine angle_asm8S O E Re ht r8 reg deg M sp h0 h1 s o1 o2 (fun i hi => ⟨(F1 i hi).1, (F1 i hi).2.1, fun r' hr i0 i1 i2 hs => ?_⟩) hout (fun nN j hj q0 => ?_) (blt_iff.mp n1) (by have := blt_iff.mp d1; omega) (beq_iff.mp c1) (fun i hi i0 => (oor_iff.mp (all_iff.mp hv i hi)).resolve_left fun k => i0 (beq_iff.mp k)) hn h
  · have a := (F1 i hi).2.2 r' hr i0 i1 i2 hs
    simp only [fl_zero, jd_sd] at a
    simpa using a
  · rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (four_iff.mp k j hj) with k | k
      · exact absurd (beq_iff.mp k) q0
      · exact k
end angle

variable {nf FL WL UL ET LN CC H EN YS m k : ℕ} {G : Gr} {Jj : Jc} {c0 : ℝ} {l : List ℕ} {J : List Nd} {Q : Pm} {U : Vl} {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

/-- **The check JOINT with a price of the star of the vertex of degree 8 with its second ring is sound**, all known faces at once: a state of the search with an accepted certificate has no completion.
`Q`: the parameters of the prices, `o` times those of the check; `U`: the prices, with statement (1) (`POk`); `Jj.B`: the budget. -/
theorem joint8hS_ok {gl : ℕ} (g3 : 3 ≤ gl) {B : List (List ℕ)} {T0 : List Sl.T8} (hBl : B.flatten = l) (hL0 : ∀ L ∈ B, L.length ≤ gl) (hR : T0.length = B.length)
    (JS : Jj.S ≤ 1048576) (Jq : Jj.q ≤ 1048576) (Jb : Jj.b ≤ 2 ^ 60) {RH WH : ℕ} (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (r8 : ∀ v, (T.nbr v).card ≤ 8)
    (reg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (Hy : Hyp T c0 Y Rr g Q.q Q.e (Star.mark T)) (h0 : 0 ≤ c0) (e0 : Q.e = 0)
    (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 Rr g Q (fun _ => False) x u) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (Pk : Star.POk8 U T c0 Rr g Q)
    (hub : ∀ v u, T.edge v u → (T.nbr v).card = 8 → cod (Star.wd T v u) = WH → (RH : ℝ) ≤ Star.Rs T (pcI T c0 Rr g Q fun y => y = v ∨ T.edge v y) v)
    (oS : Q.S = Jj.o * Jj.S) (oq : Q.q = Jj.o * Jj.q) (ob : Q.b = Jj.o * Jj.b) (hB : ds T (pc T c0 Rr g Q) ≤ 3 * Jj.B) {R s : ℕ}
    (h : Sl.joint8hS gl (Sl.core (Sl.tabs m B) T0) Sl.Q U Jj G RH WH nv S nf FL R EN WL UL ET s LN CC H k YS r RR = true) : False := by
  have n31 := E.n28
  have rg := ht.toRegular
  unfold Sl.joint8hS at h
  rw [force_eq, nn_ok E] at h
  obtain ⟨r9, h⟩ := an_iff.mp h
  obtain ⟨hk, h⟩ := an_iff.mp h
  obtain ⟨hr, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  obtain ⟨km, h⟩ := an_iff.mp h
  obtain ⟨hRR, h⟩ := an_iff.mp h
  have hn : nf + 4 ≤ 2 * nv := ble_iff.mp hn
  have km : k ≤ 65535 := ble_iff.mp km
  have r9 : r ≤ 7 := ble_iff.mp r9
  have hRR : RR < 2 ^ (32 * r) := by
    have a : RR >>> (32 * r) = 0 := beq_iff.mp hRR
    rw [Nat.shiftRight_eq_div_pow] at a
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp a
  -- the rings
  have good : ∀ i < r, (rr S RR i).Good T V.n φ V.lab := fun i hi => rng_good E Re (an_iff.mp (all_iff.mp hr i hi)).1
  have no1 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y ≠ 1 := fun i hi y hy e => by
    have k := (an_iff.mp (all_iff.mp hr i hi)).2
    rw [rng_eq] at k
    have := no1_iff.mp k y hy
    omega
  have g32 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32 := fun i hi => good_lt n31 (good i hi)
  simp only [force_eq] at h
  obtain ⟨RL, hRL⟩ : ∃ RL, RL = Nat.add (Nat.mul HM (ya YS 0)) (rlm S RR r) := ⟨_, rfl⟩
  rw [← hRL] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2] at h
  obtain ⟨o1, o2, h, EM, F1⟩ := Slg.facesT_ok (ρ := rh YS S RR r) (YS := YS) (WL := WL) (K := Nat.mul 3 k) (rh_vt g32) (rh_am r9 hRR) g3 O.sl hBl hL0 hR JS Jq Jb (show r + 1 ≤ 8 by omega) (show 3 * k ≤ 262144 by omega) h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨h1', h⟩ := an_iff.mp h
  obtain ⟨n1, h1'⟩ := an_iff.mp h1'
  obtain ⟨d1, h1'⟩ := an_iff.mp h1'
  obtain ⟨hv, h⟩ := an_iff.mp h
  have hfin := blt_iff.mp h
  rw [sm_eq, sm_eq] at hfin
  have n1 : 1 ≤ V.n := blt_iff.mp n1
  have c1 : bt (cnt S FL 58 nf) 1 = 8 := beq_iff.mp h1'
  have l1 : V.lab 1 ≠ 0 := by rw [← dg_ok E le_rfl (by omega)]; have := blt_iff.mp d1; omega
  have P0' := pre_ok' E Re o1 o2
  have c8 : (T.nbr (φ 1)).card = 8 := by
    have a := fc_le8 P0' rg le_rfl n1
    rw [← cnt_ok8 E P0' rg r8 le_rfl n1, c1] at a
    exact le_antisymm (r8 _) a
  have P := part_ok8' E Re n1 l1 c8 (fun v hv => reg v _ c8 hv) o1 o2
  have r4 : ∀ v, 4 ≤ (T.nbr v).card := fun v => by
    by_cases e : v = φ 1
    · rw [e, c8]; norm_num
    · exact (reg v _ c8 e).1
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  have rle := fun {x : ℕ} (hx : x < 32) => (congrArg (rl · x) hRL).trans (rl_h (YS := YS) r9 g32 hx)
  clear hRL
  rw [rpr_eq E good] at hfin
  let K := 3 * k
  have hK : Nat.mul 3 k = K := rfl
  rw [hK] at F1 hfin
  -- the loads
  have F0 : ∀ i < nf, Slg.fF (rh YS S RR r) YS (r + 1) (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = ldF (ya YS) (rgh YS S RR r) (fac S FL 58 i) := fun i hi => rh_fF _ _ _
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj' o2 h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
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
  have E0 : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → Slg.eL (rh YS S RR r) YS (r + 1) K (drt S FL 58 nf) x y = ldG (ya YS) (rgh YS S RR r) (Fs S FL 58 nf) K x y := fun {x y} hx => by
    have i := ids hx
    unfold Slg.eL ldG
    have c' : an (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y)) (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 y) x)) = true ↔ (y, x) ∈ (Fs S FL 58 nf).flatMap dl := by
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]; exact and_iff_right hx
    by_cases c : (y, x) ∈ (Fs S FL 58 nf).flatMap dl
    · rw [if_pos (c'.mpr c), if_pos c]; exact rh_fE _ _
    · rw [if_neg fun h => c (c'.mp h), if_neg c]
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o : (fac S FL 58 i).1 < (fac S FL 58 i).2.1 ∧ (fac S FL 58 i).1 < (fac S FL 58 i).2.2 := o1 i hi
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
