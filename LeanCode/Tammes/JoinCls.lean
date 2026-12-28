import Tammes.JoinClsK
import Tammes.WgtCls2

/-! # Prices of stars for one class of degrees from three prices together (worker B)

`leaf_ok`: the inequality of a word for the sum of two ordinary prices and the weighted price, `slack`: the prices of a class in the form of the search (`StarsP`), `none`: a class that is excluded. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Join
open Tammes.Star Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
open WgtK (Wg Wo Wc Wp)

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {G : Wg} {W : Wp} {U : Vl} {C : Cl} {X : Wc} {p0 p1 p : Fin nv → Fin nv → ℝ} {P0 P1 : Pm}

/-- the value of a vertex -/
def val (T : Atlas nv) (C : Cl) (G : Wg) (X : Wc) (p0 p1 p : Fin nv → Fin nv → ℝ) (al : Fin nv → ℕ) (v : Fin nv) : ℝ :=
  C.M0.lam * Et T p0 C.M0 v + C.M1.lam * Et T p1 C.M1 v + X.lam * (Fw T p (fun v => (al v : ℝ)) (wF T G) (wO T G) v + ∑ x ∈ T.nbr v, wW T X v x (T.turn v x)) + fw C.N (cd T v) - fw C.P (cd T v)

/-- **The inequality of a word** -/
theorem leaf_ok (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (k0 : Cost T p0) (k1 : Cost T p1)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (mx : Mixed T) (H0 : VOk C.V0 T p0) (H1 : VOk C.V1 T p1)
    (B0 : ds T p0 ≤ 3 * C.M0.B) (B1 : ds T p1 ≤ 3 * C.M1.B) (t0 : (C.t0 : ℝ) = ∑ x, (f64 C.V0.L (cd T x) : ℝ)) (t1 : (C.t1 : ℝ) = ∑ x, (f64 C.V1.L (cd T x) : ℝ)) {al : Fin nv → ℕ} {v u : Fin nv}
    (k : T.edge v u) (hal : (f40 (G.V.R (cd T v)) (cod (wd T v u)) : ℝ) ≤ Fw T p (fun v => (al v : ℝ)) (wF T G) (wO T G) v) (b : f40 (U.R (cd T v)) (cod (wd T v u)) ≤ 0)
    {e : ℕ → ℕ} (h : JoinK.leaf C G U X e (cd T v) (cd T v + 4) (wd T v u) = true) :
    (C.Z : ℝ) * e (num5 (wd T v u) 0) ≤ val T C G X p0 p1 p al v ∧ (C.Z : ℝ) * e (num5r (wd T v u)) ≤ val T C G X p0 p1 p al v := by
  have hD : cd T v + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
  rw [hD] at h
  unfold JoinK.leaf at h
  simp only [fast_force] at h
  rcases orT_or h with h | h
  · exact absurd (Nat.le_of_ble_eq_true h) (mixed_cnt r reg mx k)
  rcases orT_or h with h | h
  · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_lt.mpr b)
  rcases orT_or h with h | h
  · exact absurd h (no_imp r k0 cl H0 k B0 t0 (H0.R v u k))
  rcases orT_or h with h | h
  · exact absurd h (no_imp r k1 cl H1 k B1 t1 (H1.R v u k))
  have n3 : 3 ≤ (wd T v u).length := by rw [wd_len]; exact r.degree v
  obtain ⟨a, b, m, l, hw⟩ : ∃ a b m l, wd T v u = a :: b :: m :: l := by
    match wd T v u, n3 with
    | a :: b :: m :: l, _ => exact ⟨a, b, m, l, rfl⟩
  have q := cyc_wd r k fun a b => f64 X.w (Nat.add (Nat.mul 16 (cd T v)) (Nat.add (Nat.mul 4 a) b))
  set S := WgtK.cyc (fun a b => f64 X.w (Nat.add (Nat.mul 16 (cd T v)) (Nat.add (Nat.mul 4 a) b))) (wd T v u) with hS
  have q : (S : ℝ) = ∑ x ∈ T.nbr v, wW T X v x (T.turn v x) + (T.nbr v).card * 1099511627776 := by
    rw [q]; unfold wW; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    show ∑ x ∈ T.nbr v, ((f64 X.w (16 * cd T v + (4 * cd T x + cd T (T.turn v x))) : ℕ) : ℝ) = _; ring
  set F := f40 (G.V.R (cd T v)) (cod (wd T v u)) with hF
  set E0 := e (num5 (wd T v u) 0) with hE0
  set E1 := e (num5r (wd T v u)) with hE1
  have h : comp C.V0 C.M0 (cd T v) (T.nbr v).card a b m l (wd T v u) (f40 (C.V0.R (cd T v)) (cod (wd T v u))) 0 0 (fun p n => comp C.V1 C.M1 (cd T v) (T.nbr v).card a b m l
    (wd T v u) (f40 (C.V1.R (cd T v)) (cod (wd T v u))) p n fun p n => and2 (Nat.ble (Nat.add (Nat.add (Nat.add n (Nat.mul X.lam (Nat.mul (T.nbr v).card oz))) (fw C.P (cd T v))) (Nat.mul C.Z E0))
        (Nat.add (Nat.add p (Nat.mul X.lam (Nat.add F S))) (fw C.N (cd T v))))
      (Nat.ble (Nat.add (Nat.add (Nat.add n (Nat.mul X.lam (Nat.mul (T.nbr v).card oz))) (fw C.P (cd T v))) (Nat.mul C.Z E1)) (Nat.add (Nat.add p (Nat.mul X.lam (Nat.add F S))) (fw C.N (cd T v))))) = true := by
    clear_value S F E0 E1
    rw [hw] at h ⊢
    exact h
  obtain ⟨x, y, h, d0⟩ := comp_ok r k0 H0 k B0 hw (H0.R v u k) h
  obtain ⟨x', y', h, d1⟩ := comp_ok r k1 H1 k B1 hw (H1.R v u k) h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 : y' + X.lam * ((T.nbr v).card * 1099511627776) + fw C.P (cd T v) + C.Z * E0 ≤ x' + X.lam * (F + S) + fw C.N (cd T v) := Nat.le_of_ble_eq_true h1
  have h2 : y' + X.lam * ((T.nbr v).card * 1099511627776) + fw C.P (cd T v) + C.Z * E1 ≤ x' + X.lam * (F + S) + fw C.N (cd T v) := Nat.le_of_ble_eq_true h2
  have h1 := (Nat.cast_le (α := ℝ)).mpr h1
  have h2 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast at h1 h2 d0
  have a := mul_le_mul_of_nonneg_left hal (Nat.cast_nonneg (α := ℝ) X.lam)
  rw [q] at h1 h2
  unfold val
  constructor <;> linarith

/-- the hypotheses of a class -/
structure Ok (T : Atlas nv) (C : Cl) (G : Wg) (U : Vl) (X : Wc) (p0 p1 p : Fin nv → Fin nv → ℝ) (al : Fin nv → ℕ) (B m n0 n1 n2 n3 : ℕ) : Prop where
  k0 : Cost T p0
  k1 : Cost T p1
  k2 : Cost T p
  H0 : VOk C.V0 T p0
  H1 : VOk C.V1 T p1
  B0 : ds T p0 ≤ 3 * C.M0.B
  B1 : ds T p1 ≤ 3 * C.M1.B
  B2 : ds T p ≤ 3 * B
  o0 : C.M0.ok = true
  o1 : C.M1.ok = true
  sy : X.sym = true
  t0 : C.t0 = tot (f64 C.V0.L) n0 n1 n2 n3
  t1 : C.t1 = tot (f64 C.V1.L) n0 n1 n2 n3
  fin : JoinK.fin C X G.K B m n0 n1 n2 n3 = true
  g : G.ok = true
  pr : ∀ v u, T.edge v u → (f40 (G.V.R (cd T v)) (cod (wd T v u)) : ℝ) ≤ Fw T p (fun v => (al v : ℝ)) (wF T G) (wO T G) v
  co : ∀ v x, T.edge v x → Cw T (fun v => (al v : ℝ)) (wF T G) (wO T G) v x ≤ G.K + wU T G v x (T.turn v x)
  im : ∀ v u, T.edge v u → f40 (U.R (cd T v)) (cod (wd T v u)) ≤ 0

/-- **The prices of a class.** `e` the entries of the table by degree and number of the word -/
theorem cls_ok (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {n0 n1 n2 n3 : ℕ} (n : Wide.Counts T [n0, n1, n2, n3])
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (mx : Mixed T) {al : Fin nv → ℕ} {B m : ℕ} (O : Ok T C G U X p0 p1 p al B m n0 n1 n2 n3) {e : ℕ → ℕ → ℕ}
    (h : JoinK.cls C G U X e n0 n1 n2 n3 = true) :
    C.Z ≠ 0 ∧ ∃ s : Fin nv → ℕ, ∑ v, s v ≤ m ∧ ∀ v u, T.edge v u → e (T.nbr v).card (num5 (wd T v u) 0) ≤ s v ∧ e (T.nbr v).card (num5r (wd T v u)) ≤ s v := by
  have t0 : (C.t0 : ℝ) = ∑ x, (f64 C.V0.L (cd T x) : ℝ) := by rw [O.t0, tot_sum reg n]
  have t1 : (C.t1 : ℝ) = ∑ x, (f64 C.V1.L (cd T x) : ℝ) := by rw [O.t1, tot_sum reg n]
  have key (v u) (k : T.edge v u) : (C.Z : ℝ) * e (T.nbr v).card (num5 (wd T v u) 0) ≤ val T C G X p0 p1 p al v ∧ (C.Z : ℝ) * e (T.nbr v).card (num5r (wd T v u)) ≤ val T C G X p0 p1 p al v := by
    have hD : cd T v + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
    have h := pick_leaf r reg n (F := fun d D => JoinK.leaf C G U X (e D) d D) h k
    rw [← hD]
    exact leaf_ok r reg O.k0 O.k1 cl mx O.H0 O.H1 O.B0 O.B1 t0 t1 k (O.pr v u k) (O.im v u k) h
  have pos (v) : 0 ≤ val T C G X p0 p1 p al v := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := reg v; omega)
    exact le_trans (by positivity) (key v u (mem_nbr.mp hu)).1
  have sm : ∑ v, val T C G X p0 p1 p al v < C.Z * (m + 1) := by
    have f : C.M0.lam * (3 * C.M0.K * C.M0.B) + C.M1.lam * (3 * C.M1.K * C.M1.B) + X.lam * (3 * G.K * B) + tot (fw C.N) n0 n1 n2 n3 < C.Z * (m + 1) + tot (fw C.P) n0 n1 n2 n3 := Nat.le_of_ble_eq_true O.fin
    have f := (Nat.cast_lt (α := ℝ)).mpr f
    push_cast at f
    rw [← tot_sum reg n, ← tot_sum reg n] at f
    have s := sum_Fw_le r O.k2 (I := fun v => (al v : ℝ)) (gf := wF T G) (go := wO T G) (K := (G.K : ℝ)) (u := wU T G) (w := wW T X) (wO_symm reg O.g) (fun x y z _ => wU_zero reg O.g x y z)
      (fun x y z _ => wW_zero reg O.sy x y z) O.co
    have s := s.trans (mul_le_mul_of_nonneg_left O.B2 (Nat.cast_nonneg (α := ℝ) G.K))
    have s := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) X.lam)
    have a0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left O.B0 (Nat.cast_nonneg (α := ℝ) C.M0.K)) (Nat.cast_nonneg (α := ℝ) C.M0.lam)
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left O.B1 (Nat.cast_nonneg (α := ℝ) C.M1.K)) (Nat.cast_nonneg (α := ℝ) C.M1.lam)
    simp only [val]
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, Et_sum r O.k0 reg O.o0, Et_sum r O.k1 reg O.o1]
    linarith
  have Z0 : C.Z ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, zero_mul] at sm
    exact absurd (sum_nonneg fun v _ => pos v) (not_le.mpr sm)
  have Zp : (0 : ℝ) < C.Z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero Z0)
  refine ⟨Z0, fun v => ⌊val T C G X p0 p1 p al v / C.Z⌋₊, ?_, fun v u k => ?_⟩
  · have : ((∑ v, ⌊val T C G X p0 p1 p al v / C.Z⌋₊ : ℕ) : ℝ) < (m : ℝ) + 1 := by
      push_cast
      calc ∑ v, (⌊val T C G X p0 p1 p al v / C.Z⌋₊ : ℝ) ≤ ∑ v, val T C G X p0 p1 p al v / C.Z := sum_le_sum fun v _ => Nat.floor_le (div_nonneg (pos v) Zp.le)
        _ = (∑ v, val T C G X p0 p1 p al v) / C.Z := by rw [sum_div]
        _ < m + 1 := by rw [div_lt_iff₀ Zp]; linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · obtain ⟨h1, h2⟩ := key v u k
    exact ⟨Nat.le_floor (by rw [le_div_iff₀ Zp]; linarith), Nat.le_floor (by rw [le_div_iff₀ Zp]; linarith)⟩

/-- what the tables of a case say: the ordinary bounds of two costs, the prices of the weighted stars, the words that do not occur -/
structure Tabs (c0 : ℝ) (nv : ℕ) (P0 P1 : Pm) (V0 V1 : Vl) (W : Wp) (G : Wg) (U : Vl) (Bm : ℕ) : Prop where
  c1 : c0 < 1
  big : 9 < nv
  F0 : RowsOk c0 nv P0 V0
  F1 : RowsOk c0 nv P1 V1
  O : WOk c0 nv W G U 0
  Q : ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g W.q 0 (mark T) → Cost T (pc T c0 R g (pw W))
  M : ImpT c0 nv W U Bm

theorem Tabs.ok {Bm B m n0 n1 n2 n3 : ℕ} (S : Tabs c0 nv P0 P1 C.V0 C.V1 W G U Bm) (le : B ≤ Bm) (H : Geo c0 T) (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3])
    (k : JoinK.ok C G X P0 P1 (pw W) nv B m n0 n1 n2 n3 = true) : Mixed T ∧ ∃ p0 p1 p al, Ok T C G U X p0 p1 p al B m n0 n1 n2 n3 := by
  unfold JoinK.ok at k
  simp only [and2_iff] at k
  obtain ⟨⟨o0, o1, sy⟩, ⟨b0, b1, b2⟩, ⟨t0, t1⟩, f⟩ := k
  have M : ImpT c0 nv W U B := fun d hd => by
    obtain ⟨l, h1, h2⟩ := S.M d hd
    exact ⟨l, h1, fun l' hl r hr => ⟨lt_of_le_of_lt (Nat.mul_le_mul_left 256 le) (h2 l' hl r hr).1, (h2 l' hl r hr).2⟩⟩
  obtain ⟨Y, R, g, Hh, I⟩ := H.data S.c1
  obtain ⟨c0', v0⟩ := S.F0 T Y R g (Hh P0) reg
  obtain ⟨c1', v1⟩ := S.F1 T Y R g (Hh P1) reg
  obtain ⟨Y', R', g', H2, mx, Cp, C', b, hB⟩ := H.wok S.c1 S.Q M S.big r reg n b2
  choose al hal hco using fun v => star_one S.O reg mx H2 Cp C' v (b v)
  exact ⟨mx, _, _, _, al, ⟨c0', c1', Cp, v0, v1, bud_ok (Hh P0) I.degsum reg n b0, bud_ok (Hh P1) I.degsum reg n b1, hB, o0, o1, sy, Nat.eq_of_beq_eq_true t0, Nat.eq_of_beq_eq_true t1, f, S.O.ok, hal, hco, b⟩⟩

/-- **The prices of the stars of a class.** -/
theorem slack {Bm B n0 n1 n2 n3 : ℕ} (S : Tabs c0 nv P0 P1 C.V0 C.V1 W G U Bm) (le : B ≤ Bm) {Z : Wide.Cls} (k : JoinK.ok C G X P0 P1 (pw W) nv B Z.B n0 n1 n2 n3 = true)
    (h : JoinK.cls C G U X (Wide.ent0 Z.t) n0 n1 n2 n3 = true) : Wide.StarsP (Geo (nv := nv) c0) Z [n0, n1, n2, n3] := by
  intro T r reg n H
  obtain ⟨mx, p0, p1, p, al, O⟩ := S.ok le H r reg n k
  obtain ⟨-, s, h1, h2⟩ := cls_ok r reg n H.clique mx O h
  refine ⟨s, h1, fun v u e => ?_⟩
  have e' : T.edge v (T.turn v u) := r.rev (r.corner e).yx
  obtain ⟨a, b⟩ := h2 v _ e'
  rw [Wide.ent0_eq _ (reg v).1 (reg v).2] at a b
  rw [num5r_eq, ← word_wd r reg e] at b
  have a' : num5 (wd T v (T.turn v u)) 0 = Wide.wnum (T.word v u).reverse := by rw [word_wd r reg e, List.reverse_reverse, num5_eq]; rfl
  rw [a'] at a
  exact ⟨b, a⟩

/-- **An excluded class** -/
theorem none {Bm B n0 n1 n2 n3 : ℕ} (S : Tabs c0 nv P0 P1 C.V0 C.V1 W G U Bm) (le : B ≤ Bm) (k : JoinK.ok C G X P0 P1 (pw W) nv B 0 n0 n1 n2 n3 = true) (z : C.Z = 0)
    (h : JoinK.cls C G U X (fun _ _ => 0) n0 n1 n2 n3 = true) (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) (H : Geo c0 T) : False := by
  obtain ⟨mx, p0, p1, p, al, O⟩ := S.ok le H r reg n k
  exact (cls_ok r reg n H.clique mx O h).1 z

end Tammes.Join
