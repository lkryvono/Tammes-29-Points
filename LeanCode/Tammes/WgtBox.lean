import Tammes.WgtK
import Tammes.WgtPatch
import Tammes.FaceBox

/-! # Box trees give lower bounds for weighted stars (worker B)

`ring_wgt`: an accepted tree of `Tammes/WgtK.lean` proves its price for the weighted cost `Fw` of a star with its second ring (`Tammes/WgtSum.lean`). -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff InF BoxBound)
open BoxK (fld Tr trOK cutH cutL full Bb)
open WgtK (Wp Pz up sel)

variable {c0 : ℝ} {m : ℕ} {l : List ℕ} {W : Wp} {L : List Bb}

/-- the constants as parameters of a cost -/
def pw (W : Wp) : Pm := ⟨[], W.S, W.b, W.q, 0, 0⟩
/-- the edge `E` between faces of the weights `x`, `y`, without the quadratic coefficients of the faces -/
def ke (W : Wp) (E x y : ℕ) : Ed := ((ed E).1, (ed E).2.1 - W.q * (min x y : ℕ), (ed E).2.2)

theorem wtw_ok {om x y : ℕ} {f : ℕ → Bool} (h : WgtK.wt W om x y f = true) : ∃ a : ℕ, f a = true ∧ -(a : ℤ) = ((x : ℤ) - 1048576) + ((y : ℤ) - 1048576) - 2 * ((W.S : ℤ) * om) := by
  unfold WgtK.wt at h
  simp only [fast_force] at h
  cases e : Nat.ble (Nat.add x y) (Nat.add (Nat.mul 2 (Nat.mul W.S om)) 2097152) with
  | false => rw [e] at h; exact absurd h (by simp)
  | true =>
    rw [e] at h
    have e : x + y ≤ 2 * (W.S * om) + 2097152 := Nat.le_of_ble_eq_true e
    refine ⟨_, h, ?_⟩
    show -((2 * (W.S * om) + 2097152 - (x + y) : ℕ) : ℤ) = _
    rw [Nat.cast_sub e]; push_cast; ring

theorem ed_add {E d : ℕ} (h : fE E 16 + d < 65536) : ed (E + 65536 * d) = ((ed E).1, (ed E).2.1 + d, (ed E).2.2) := by
  rw [fE_eq] at h
  norm_num at h
  have h0 : fE (E + 65536 * d) 0 = fE E 0 := by rw [fE_eq, fE_eq]; norm_num
  have h1 : fE (E + 65536 * d) 16 = fE E 16 + d := by rw [fE_eq, fE_eq]; norm_num; omega
  have h2 : fE (E + 65536 * d) 32 = fE E 32 := by rw [fE_eq, fE_eq]; norm_num; omega
  have h3 : fE (E + 65536 * d) 48 = fE E 48 := by rw [fE_eq, fE_eq]; norm_num; omega
  unfold ed; rw [h0, h1, h2, h3]; push_cast; rfl
theorem up_ok {E x y : ℕ} {f : ℕ → Bool} (h : up W E x y f = true) : ∃ E' : ℕ, f E' = true ∧ ed E' = sh (W.q * x) (ke W E x y) := by
  unfold WgtK.up at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : fE E 16 + W.q * (x - y) < 65536 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h1)
  refine ⟨_, h2, (ed_add h1).trans ?_⟩
  unfold sh ke
  have : ((W.q * (x - y) : ℕ) : ℤ) = W.q * x - W.q * (min x y : ℕ) := by
    rcases le_total x y with c | c
    · rw [Nat.sub_eq_zero_of_le c, min_eq_left c]; push_cast; ring
    · rw [min_eq_right c, Nat.cast_mul, Nat.cast_sub c]; ring
  rw [this]; simp only [Prod.mk.injEq, true_and, and_true]; ring
theorem ke_comm (E x y : ℕ) : ke W E x y = ke W E y x := by unfold ke; rw [min_comm]
theorem ke_rv (E x y : ℕ) : ke W (rv E) x y = Ed.rev (ke W E x y) := by unfold ke; rw [ed_rv]; rfl
theorem ke_self (E x : ℕ) : sh (W.q * x) (ke W E x x) = ed E := by unfold sh ke; rw [min_self]; simp
theorem ke0 (E x y : ℕ) : 0 ≤ (ke W E x y).1 ∧ 0 ≤ (ke W E x y).2.1 + (W.q : ℤ) * x ∧ 0 ≤ (ke W E x y).2.1 + (W.q : ℤ) * y := by
  have a := ed0 E
  have hx : (W.q : ℤ) * (min x y : ℕ) ≤ W.q * x := mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_left x y) (Int.natCast_nonneg _)
  have hy : (W.q : ℤ) * (min x y : ℕ) ≤ W.q * y := mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right x y) (Int.natCast_nonneg _)
  refine ⟨a.1, ?_, ?_⟩ <;> · show 0 ≤ (ed E).2.1 - _ + _; linarith [a.2]
theorem ed_bdw {Q : ℕ} (h : Q < 65536) : ed (65536 * Q) = (0, (Q : ℤ), 0) := ed_bd (P := ⟨[], 0, 0, Q, 0, 0⟩) h
theorem sel_eq (n a b : ℕ) : sel n a b = if n = 0 then a else b := by cases n <;> rfl
theorem sel_sub {n h a b : ℕ} (k : h < n) : sel (n - (h + 1)) a b = if h + 1 = n then a else b := by rw [sel_eq]; exact if_congr (by omega) rfl rfl
theorem nth_drop (l : List ℕ) (i : ℕ) : nth (l.drop 1) i = nth l (i + 1) := by rw [nth_eq, nth_eq]; cases l <;> simp
theorem wsum_eq (al d : ℕ) (be : List ℕ) : ∀ w ga : List ℕ, WgtK.wsum al d w be ga = d * al + (sumL be + ∑ i ∈ range w.length, nth w i * nth ga i) := by
  have key : ∀ w ga : List ℕ, (List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0) (fun n _ ih l => Nat.add (Nat.mul n (nth l 0)) (ih (l.drop 1))) w ga : ℕ) = ∑ i ∈ range w.length, nth w i * nth ga i := by
    intro w
    induction w with
    | nil => intro ga; rfl
    | cons n w ih =>
      intro ga
      rw [List.length_cons, sum_range_succ']
      have := ih (ga.drop 1)
      simp only [nth_drop] at this
      show n * nth ga 0 + (List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0) (fun n _ ih l => Nat.add (Nat.mul n (nth l 0)) (ih (l.drop 1))) w (ga.drop 1) : ℕ) = _
      rw [this]; exact Nat.add_comm _ _
  intro w ga
  unfold WgtK.wsum; rw [key]; rfl

variable {nv : ℕ} {T : Atlas nv} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V}

/-- the weighted cost of the star of `v` with its second ring, counted from the neighbour `u`: weights `al`, `be i`, `ga i` -/
def Wr (T : Atlas nv) (p : Fin nv → Fin nv → ℝ) (v u : Fin nv) (w be ga : List ℕ) (al : ℕ) : ℝ :=
  ∑ i ∈ range w.length, ((al : ℝ) * p v (lk T v u i) + nth be i * p (lk T v u (i + 1)) (lk T v u i) + nth ga i * ∑ j ∈ range (nth w i), p (lk T v u i) (lk T (lk T v u i) v (2 + j)))

theorem lrw_ok {d' : List ℕ} (G : BoxK.Good c0 m l d' L) (H : Hyp T c0 Y R g W.q 0 (mark T)) {w be ga : List ℕ} {al s : ℕ} {r : BoxK.Lr} {Z : ℕ}
    (h : WgtK.lrOK W L w be ga al s r Z = true) (hbe : be.length = w.length) {v u : Fin nv}
    (e : T.edge v u) (hw : Word T v u w) (w6 : ∀ i < w.length, nth w i ≤ 6) (hZ : InZ (16 * w.length) Z (XR T c0 R g v u)) : (s : ℝ) ≤ Wr T (pc T c0 R g (pw W)) v u w be ga al := by
  obtain ⟨hd, hw⟩ := hw
  unfold WgtK.lrOK at h
  simp only [and2_iff, all_iff, lenLL, fast_force] at h
  unfold Wr
  rw [← hd] at w6 hZ hbe ⊢
  rw [len_eq w, ← hd] at h
  set d := (T.nbr v).card with hdd
  obtain ⟨⟨d4, l1, l2, l3, l4⟩, hF, k⟩ := h
  have d4 : 4 ≤ d := Nat.le_of_ble_eq_true d4
  have l1 : lng r.m = d := Nat.eq_of_beq_eq_true l1
  have l2 : lng r.MC = d := Nat.eq_of_beq_eq_true l2
  have l3 : lng r.MO = d := Nat.eq_of_beq_eq_true l3
  have l4 : r.MF.length = d := Nat.eq_of_beq_eq_true l4
  have lw' : lng w = d := by rw [len_eq, hd]
  have hn (i : ℕ) : (T.nbr (lk T v u i)).card = nth w (i % d) + 4 := by
    rw [lk_mod H.r e i, nth_eq]; exact hw _ (by rw [← hd]; exact Nat.mod_lt _ (by omega))
  have F (i : ℕ) (hi : i < d) := hF i hi
  have md (i : ℕ) (hi : i < d) : i % d = i := Nat.mod_eq_of_lt hi
  -- the edges of the box
  have E0 (i : ℕ) (hi : i < d) : InF (fld Z (16 * i)) (xx c0 R g v (lk T v u i)) := by
    have := hZ (16 * i) (by omega); unfold XR at this
    rwa [if_pos (by omega), show 16 * i / 16 = i by omega] at this
  have E1 (i : ℕ) (hi : i < d) : InF (fld Z (16 * i + 1)) (xx c0 R g (lk T v u i) (lk T v u (i + 1))) := by
    have := hZ (16 * i + 1) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_pos (by omega), show (16 * i + 1) / 16 = i by omega] at this
  have E2 (i j : ℕ) (hi : i < d) (hj : j ≤ 6) : InF (fld Z (16 * i + (2 + j))) (xx c0 R g (lk T v u i) (lk T (lk T v u i) v (2 + j))) := by
    have := hZ (16 * i + (2 + j)) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (16 * i + (2 + j)) / 16 = i by omega, show (16 * i + (2 + j)) % 16 = 2 + j by omega] at this
  have E3 (i j : ℕ) (hi : i < d) (hj : j < 6) : InF (fld Z (16 * i + (9 + j))) (xx c0 R g (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1))) := by
    have := hZ (16 * i + (9 + j)) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (16 * i + (9 + j)) / 16 = i by omega, show (16 * i + (9 + j)) % 16 - 7 = 2 + j by omega] at this
  have E4 (i : ℕ) (hi : i < d) : InF (fld Z (16 * ((i + 1) % d))) (xx c0 R g (lk T v u (i + 1)) v) := by
    have := E0 ((i + 1) % d) (Nat.mod_lt _ (by omega))
    rwa [← lk_mod H.r e, ← H.xr (lk_edge H.r e _)] at this
  have bp1 (i : ℕ) (hi : i < d) : ((i + 1) % d + (d - 1)) % d = i := by rw [Nat.mod_add_mod, show i + 1 + (d - 1) = i + d by omega, Nat.add_mod_right, md i hi]
  let be' : ℕ → ℕ := fun i => nth be (i % d)
  let ga' : ℕ → ℕ := fun i => nth ga (i % d)
  let bp : ℕ → ℕ := fun i => nth be ((i % d + (d - 1)) % d)
  let n : ℕ → ℕ := fun i => nth w (i % d)
  let mm : ℕ → ℤ := fun i => (nth r.m (i % d) : ℤ) - 1048576
  let Wd : ℕ → Ed := fun i => ke W (nth r.W (i % d)) al al
  let Zd : ℕ → Ed := fun i => ke W (nth r.Z (i % d)) al (be' i)
  let Uf : ℕ → ℕ → Ed := fun i k => ke W (nth (nthL r.U i) k) (if k = nth w i then nth be i else nth ga i) (if k = 0 then nth be ((i + (d - 1)) % d) else nth ga i)
  let U : ℕ → ℕ → Ed := fun i => Uf (i % d)
  have key : ∀ i < d, LF T c0 R g (W.S * (al : ℤ)) (W.q * (al : ℤ)) (W.b * (al : ℤ)) 0 0 (mark T) v (lk T v u i) (lk T v u (i + 1)) (((r.m0 : ℤ) - 1048576) + mm i) (mm i + mm (i + 1)) (((r.m0 : ℤ) - 1048576) + mm (i + 1))
        (sh (W.q * (al : ℤ)) (Wd i)) (sh (W.q * (al : ℤ)) (Zd i)) (sh (W.q * (al : ℤ)) (Wd (i + 1)).rev) false false false ((nth r.MC (i % d) : ℤ) - 1099511627776)
      ∧ LF T c0 R g (W.S * (be' i : ℤ)) (W.q * (be' i : ℤ)) (W.b * (be' i : ℤ)) 0 0 (mark T) (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (n i + 2)) (mm i + mm (i + 1)) (mm i) (mm (i + 1))
        (sh (W.q * (be' i : ℤ)) (Zd i).rev) (sh (W.q * (be' i : ℤ)) (U i (n i))) (sh (W.q * (be' i : ℤ)) (U (i + 1) 0).rev) false false true ((nth r.MO (i % d) : ℤ) - 1099511627776)
      ∧ lng (nthL r.MF (i % d)) = nth w (i % d)
      ∧ ∀ j < n i, LF T c0 R g (W.S * (ga' i : ℤ)) (W.q * (ga' i : ℤ)) (W.b * (ga' i : ℤ)) 0 0 (mark T) (lk T v u i) (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1)) (mm i) 0 (mm i)
        (sh (W.q * (ga' i : ℤ)) (U i j)) (0, W.q * (ga' i : ℤ), 0) (sh (W.q * (ga' i : ℤ)) (U i (j + 1)).rev) false true true ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776) := by
    intro i hi
    have h := F i hi
    unfold WgtK.ringFace at h
    simp only [fast_force] at h
    rw [show Nat.mod (Nat.add i 1) d = (i + 1) % d from rfl, show Nat.mod (Nat.add i (Nat.sub d 1)) d = (i + (d - 1)) % d from rfl] at h
    obtain ⟨a0, h, e0⟩ := wtw_ok h
    obtain ⟨a1, h, e1⟩ := wtw_ok h
    obtain ⟨a2, h, e2⟩ := wtw_ok h
    obtain ⟨b1, h, f1⟩ := wtw_ok h
    obtain ⟨bx, h, fx⟩ := wtw_ok h
    obtain ⟨bY, h, fy⟩ := wtw_ok h
    obtain ⟨ax, h, ex⟩ := wtw_ok h
    obtain ⟨o, h, eo⟩ := wtw_ok h
    simp only [and2_iff, all_iff] at h
    obtain ⟨h1, h2, h3, h5, h4⟩ := h
    obtain ⟨B0, h1, g1⟩ := up_ok h1
    obtain ⟨B1, h2, g2⟩ := up_ok h2
    obtain ⟨A1, h2, g3⟩ := up_ok h2
    obtain ⟨C1, h2, g4⟩ := up_ok h2
    have h5 : W.q * nth ga i < 65536 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h5)
    rw [z0_eq, add_zero] at fx fy ex eo
    have w6 := w6 i hi
    have hni := hn i
    have bn : bp (i + 1) = nth be i := by show nth be (((i + 1) % d + (d - 1)) % d) = _; rw [bp1 i hi]
    have be1 : be' i = nth be i := by show nth be (i % d) = _; rw [md i hi]
    have ga1 : ga' i = nth ga i := by show nth ga (i % d) = _; rw [md i hi]
    have n1 : n i = nth w i := by show nth w (i % d) = _; rw [md i hi]
    have m1 : mm i = (nth r.m i : ℤ) - 1048576 := by show (nth r.m (i % d) : ℤ) - _ = _; rw [md i hi]
    have W1 : Wd i = ke W (nth r.W i) al al := by show ke W (nth r.W (i % d)) al al = _; rw [md i hi]
    have Z1 : Zd i = ke W (nth r.Z i) al (nth be i) := by show ke W (nth r.Z (i % d)) al (be' i) = _; rw [md i hi, be1]
    have U1 (k : ℕ) : U i k = ke W (nth (nthL r.U i) k) (if k = nth w i then nth be i else nth ga i) (if k = 0 then nth be ((i + (d - 1)) % d) else nth ga i) := by
      show Uf (i % d) k = _; rw [md i hi]
    have U2 : U (i + 1) 0 = ke W (nth (nthL r.U ((i + 1) % d)) 0) (if nth w ((i + 1) % d) = 0 then nth be ((i + 1) % d) else nth ga ((i + 1) % d)) (nth be i) := by
      have a : U (i + 1) 0 = Uf ((i + 1) % d) 0 := rfl
      rw [a]; simp only [Uf, if_true, bp1 i hi, eq_comm (a := 0)]
    rw [md i hi] at hni ⊢
    rw [W1, Z1, m1, be1, ga1, n1]
    -- the vertex opposite to the centre
    have xe := lk_edge H.r e i
    have e' := H.r.rev xe
    have last : lk T (lk T v u i) v (nth w i + 3) = lk T v u (i + 1) := by
      have := lk_last H.r xe
      rw [hni, lk_succ, lk_zero, show nth w i + 4 - 1 = nth w i + 3 by omega, ← lk_succ] at this
      exact this
    have one : lk T (lk T v u (i + 1)) v 1 = lk T v u i := by
      have := lk_one H.r xe
      rw [show T.turn v (lk T v u i) = lk T v u (i + 1) from (lk_succ i).symm] at this; exact this
    have tO : T.Tri (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (nth w i + 2)) := by
      have := lk_tri H.r e' (nth w i + 2)
      rw [show lk T (lk T v u i) v (nth w i + 2 + 1) = lk T v u (i + 1) from last] at this
      exact this.rot.rot
    have two : lk T (lk T v u (i + 1)) v 2 = lk T (lk T v u i) v (nth w i + 2) := by
      show lk T (lk T v u (i + 1)) v (1 + 1) = _
      rw [lk_succ, one]; exact tO.a.next
    have E5 : InF (fld Z (16 * ((i + 1) % d) + 2)) (xx c0 R g (lk T (lk T v u i) v (nth w i + 2)) (lk T v u (i + 1))) := by
      have := E2 ((i + 1) % d) 0 (Nat.mod_lt _ (by omega)) (by omega)
      rw [← lk_mod H.r e] at this
      rw [← two, H.xr (lk_edge H.r (H.r.rev (lk_edge H.r e (i + 1))) 2)]
      exact this
    have Hw (z : ℕ) : Hyp T c0 Y R g ((W.q : ℤ) * z) 0 (mark T) := H.other (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    refine ⟨?_, ?_, Nat.eq_of_beq_eq_true h3, fun j hj => ?_⟩
    · have f := x0_ok (P := Pz) G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h1
      rw [sd_eq e0, sd_eq e1, sd_eq e2, ed_rv, g1, ← ke_self (W := W) (nth r.W i) al, ← ke_self (W := W) (nth r.W ((i + 1) % d)) al] at f
      exact (Hw al).face_box (lk_tri H.r e i) f (E0 i hi) (E1 i hi) (E4 i hi)
    · have f := x2_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h2
      rw [sd_eq f1, sd_eq fx, sd_eq fy, g2, g3, g4, ke_rv, ke_rv, sel_eq, sel_eq, ke_comm (nth r.Z i) (nth be i) al, ke_comm (nth (nthL r.U ((i + 1) % d)) 0) (nth be i)] at f
      rw [U1, U2, if_pos rfl]
      exact (Hw (nth be i)).face_box tO f (by rw [H.xr (lk_tri H.r e i).uy]; exact E1 i hi) (by
          have := E2 i (nth w i) hi w6
          show InF (fld Z (16 * i + (2 + nth w i))) _
          rwa [Nat.add_comm 2 (nth w i)] at this ⊢) E5
    · have h4 := h4 j hj
      obtain ⟨A2, h4, g5⟩ := up_ok h4
      obtain ⟨C2, h4, g6⟩ := up_ok h4
      have f := x4_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h4
      rw [show Nat.sub (nth w i) (Nat.add j 1) = nth w i - (j + 1) from rfl, sel_sub hj, ke_comm, ke_rv] at g6
      rw [sel_eq] at g5
      rw [sel_eq, if_neg (by omega)] at ex
      rw [sd_eq ex, sd_eq eo, sd_eq ex, g5, g6, show ed (Nat.mul 65536 (Nat.mul W.q (nth ga i))) = (0, (W.q : ℤ) * (nth ga i : ℤ), 0) from (ed_bdw h5).trans (by rw [Nat.cast_mul])] at f
      rw [U1, U1, if_neg (show j ≠ nth w i by omega), if_neg (show j + 1 ≠ 0 by omega)]
      exact (Hw (nth ga i)).face_box (lk_tri H.r e' (2 + j)) f (E2 i j hi (by omega)) (E3 i j hi (by omega))
        (by
          rw [H.xr (lk_edge H.r e' _)]
          have := E2 i (j + 1) hi (by omega)
          show InF (fld Z (16 * i + (3 + j))) _
          rwa [show 3 + j = 2 + (j + 1) by ring])
  have := H.R_wgt (S := (W.S : ℤ)) (b := (W.b : ℤ)) (an := 0) e hdd.symm (n := n) hn (al := (al : ℤ)) (be := fun i => (be' i : ℤ)) (ga := fun i => (ga' i : ℤ)) (bp := fun i => (bp i : ℤ))
    (by simp only [bp, Nat.mod_self, Nat.zero_mod]) (fun i hi => by simp only [bp, be']; rw [bp1 i hi, md i hi]) (Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _)
    (m0 := (r.m0 : ℤ) - 1048576) (m := mm) (W := Wd) (Z := Zd) (U := U)
    (MC := fun i => (nth r.MC (i % d) : ℤ) - 1099511627776) (MO := fun i => (nth r.MO (i % d) : ℤ) - 1099511627776)
    (MF := fun i j => (nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776)
    (by simp only [mm, Nat.mod_self, Nat.zero_mod]) (by simp only [Wd, Nat.mod_self, Nat.zero_mod])
    (by show Uf (d % d) = Uf (0 % d); rw [Nat.mod_self, Nat.zero_mod])
    (fun _ _ => ⟨(ke0 _ _ _).1, (ke0 _ _ _).2.1⟩) (fun _ _ => ke0 _ _ _)
    (fun i _ k _ => by
      have a := ke0 (W := W) (nth (nthL r.U (i % d)) k) (if k = nth w (i % d) then nth be (i % d) else nth ga (i % d)) (if k = 0 then nth be ((i % d + (d - 1)) % d) else nth ga (i % d))
      have b1 : (if k = n i then (W.q : ℤ) * (be' i : ℕ) else W.q * (ga' i : ℕ)) = W.q * ((if k = nth w (i % d) then nth be (i % d) else nth ga (i % d) : ℕ) : ℤ) := by
        by_cases c : k = nth w (i % d)
        · rw [if_pos c, if_pos c]
        · rw [if_neg c, if_neg c]
      have b2 : (if k = 0 then (W.q : ℤ) * (bp i : ℕ) else W.q * (ga' i : ℕ)) = W.q * ((if k = 0 then nth be ((i % d + (d - 1)) % d) else nth ga (i % d) : ℕ) : ℤ) := by
        by_cases c : k = 0
        · rw [if_pos c, if_pos c]
        · rw [if_neg c, if_neg c]
      rw [b1, b2]
      exact a)
    (fun i hi => (key i hi).1) (fun i hi => (key i hi).2.1) (fun i hi => (key i hi).2.2.2)
  have fin : ∑ i ∈ range d, (((al : ℤ) : ℝ) * cost T c0 R g W.S W.q W.b 0 0 (mark T) v (lk T v u i) + ((be' i : ℤ) : ℝ) * cost T c0 R g W.S W.q W.b 0 0 (mark T) (lk T v u (i + 1)) (lk T v u i)
      + ((ga' i : ℤ) : ℝ) * ∑ j ∈ range (n i), cost T c0 R g W.S W.q W.b 0 0 (mark T) (lk T v u i) (lk T (lk T v u i) v (2 + j)))
      = ∑ i ∈ range d, ((al : ℝ) * pc T c0 R g (pw W) v (lk T v u i) + nth be i * pc T c0 R g (pw W) (lk T v u (i + 1)) (lk T v u i)
        + nth ga i * ∑ j ∈ range (nth w i), pc T c0 R g (pw W) (lk T v u i) (lk T (lk T v u i) v (2 + j))) :=
    sum_congr rfl fun i hi => by simp only [be', ga', n]; rw [md i (mem_range.mp hi)]; rfl
  refine le_trans ?_ (this.trans (le_of_eq fin))
  have k := score_ok k
  have a3 : ∑ i ∈ range d, ((mm i : ℤ) : ℝ) = (sumL r.m : ℕ) - 1048576 * d := by
    simp only [mm]
    rw [sumL_eq, l1]; push_cast
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_congr rfl fun i hi => by rw [md i (mem_range.mp hi)]]; ring
  have a4 : ∑ i ∈ range d, (((W.b : ℤ) : ℝ) * ((al : ℤ) : ℝ) + ((nth r.MC (i % d) : ℤ) - 1099511627776 : ℤ) + (((W.b : ℤ) : ℝ) * ((be' i : ℤ) : ℝ) + ((nth r.MO (i % d) : ℤ) - 1099511627776 : ℤ))
      + ∑ j ∈ range (n i), (((W.b : ℤ) : ℝ) * ((ga' i : ℤ) : ℝ) + ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776 : ℤ)))
      = W.b * (WgtK.wsum al d w be ga : ℕ) - (2 * d + (sumL w : ℕ)) * 1099511627776 + (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    rw [wsum_eq, ← hd, sumLL_eq, l4, sumL_eq w, lw', sumL_eq r.MC, l2, sumL_eq r.MO, l3, sumL_eq be, len_eq, hbe]
    push_cast
    have t : ∀ i ∈ range d, ((W.b : ℝ) * al + ((nth r.MC (i % d) : ℝ) - 1099511627776) + ((W.b : ℝ) * (be' i) + ((nth r.MO (i % d) : ℝ) - 1099511627776))
        + ∑ j ∈ range (n i), ((W.b : ℝ) * (ga' i) + ((nth (nthL r.MF (i % d)) j : ℝ) - 1099511627776)))
        = W.b * al + W.b * nth be i + W.b * (nth w i * nth ga i) - 2 * 1099511627776 - nth w i * 1099511627776 + nth r.MC i + nth r.MO i + (sumL (nthL r.MF i) : ℕ) := fun i hi => by
      have hi := mem_range.mp hi
      have := (key i hi).2.2.1
      simp only [be', ga', n]
      rw [md i hi] at this ⊢
      rw [sumL_eq, this]
      push_cast
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [sum_congr rfl t]
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, ← mul_sum]; ring
  rw [a3, a4]
  have e0 : ((Nat.add s (Nat.mul W.b (WgtK.wsum al d w be ga)) : ℕ) : ℝ) = s + W.b * (WgtK.wsum al d w be ga : ℕ) := by show ((s + W.b * WgtK.wsum al d w be ga : ℕ) : ℝ) = _; push_cast; ring
  have e1 : ((Nat.add r.m0 (sumL r.m) : ℕ) : ℝ) = r.m0 + (sumL r.m : ℕ) := by show ((r.m0 + sumL r.m : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add d 1 : ℕ) : ℝ) = d + 1 := by show ((d + 1 : ℕ) : ℝ) = _; push_cast; ring
  have e3 : ((Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF) : ℕ) : ℝ) = (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    show ((sumL r.MC + sumL r.MO + sumLL r.MF : ℕ) : ℝ) = _; push_cast; ring
  have e4 : ((Nat.add (Nat.mul 2 d) (sumL w) : ℕ) : ℝ) = 2 * d + (sumL w : ℕ) := by show ((2 * d + sumL w : ℕ) : ℝ) = _; push_cast; ring
  have b0 : ((Pz.b : ℕ) : ℝ) = 0 := Nat.cast_zero
  have b1 : ((Pz.e : ℕ) : ℝ) = 0 := Nat.cast_zero
  rw [e0, e1, e2, e3, e4, b0, b1] at k
  push_cast at k ⊢
  linarith

/-- **A weighted star with its second ring** -/
theorem ring_wgt {d' : List ℕ} (G : BoxK.Good c0 m l d' L) (H : Hyp T c0 Y R g W.q 0 (mark T)) {w be ga : List ℕ} {al s : ℕ} {t : Tr BoxK.Lr} (h : WgtK.ringOK W L w be ga al s t = true)
    {v u : Fin nv} (e : T.edge v u) (hw : Word T v u w) : (s : ℝ) ≤ Wr T (pc T c0 R g (pw W)) v u w be ga al := by
  unfold WgtK.ringOK at h
  rw [and2_iff, and2_iff, and2_iff, all_iff] at h
  obtain ⟨⟨hb, _⟩, h6, h⟩ := h
  have hb : lng be = lng w := Nat.eq_of_beq_eq_true hb
  rw [len_eq] at h6 h
  rw [len_eq, len_eq] at hb
  refine tree_ok (K := 16 * w.length) (X := XR T c0 R g v u) (fun a Z h i => lrw_ok G H h hb e hw (fun i hi => Nat.le_of_ble_eq_true (h6 i hi)) i) t _ h (full_ok _ fun p _ => ?_)
  have xe (i : ℕ) := H.r.rev (lk_edge H.r e i)
  unfold XR; split_ifs
  · exact H.x0 (lk_edge H.r e _)
  · exact H.x0 (lk_tri H.r e _).uy
  · exact H.x0 (lk_edge H.r (xe _) _)
  · exact H.x0 (lk_tri H.r (xe _) _).uy

end Tammes.Star
