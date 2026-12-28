import Tammes.CubExit
import Tammes.CubStp
import Tammes.LocBox

/-! # Cubic passes that lead from a box to the neighbourhood of the reference (worker D)

`Go M Lo Hi Lo' Hi'`: every set of products with the angle sums of the map `M` that lies in the box `Lo, Hi` lies in the box `Lo', Hi'`. A pass gives such a step (`stp_go`), steps are joined (`Go.trans`).
`enter_box`: a configuration in the box `X` of the tree checker with products at most `c1` lies in the box `Lo, Hi`; the upper ends may be cut at `c1` (`tkc`). `near_of_go`: if the last box
lies in the neighbourhood of the reference (`endC`), every configuration in `X` with products at most `c1` is near the reference. `near_of_leaf`: the field `near` of the main theorem from a tree of boxes
that ends in `X`. All statements are for any number of points. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub
open CertK.Row Finset CertK Gen Hull27
open scoped RealInnerProductSpace

/-! ## Steps -/
/-- every set of products with the angle sums in the box `Lo, Hi` lies in the box `Lo', Hi'` -/
def Go (M : Map) (Lo Hi Lo' Hi' : ℕ) : Prop := ∀ x : ℕ → ℝ, AngS M.nv M.fs x → InB M.h M.fs Lo Hi x → InB M.h M.fs Lo' Hi' x
theorem Go.trans {M : Map} {a b c d e f : ℕ} (g : Go M a b c d) (k : Go M c d e f) : Go M a b e f := fun x ax i => k x ax (g x ax i)
theorem Go.void {M : Map} {a b c d : ℕ} (g : Go M a b c d) (v : Void M c d) : Void M a b := fun x ax i => v x ax (g x ax i)
/-- **A pass is a step.** The same evaluation in the kernel as `stp_pass`. -/
theorem stp_go {M : Map} (m : M.Ok) (B : Tables) {an : ℕ} (a : Anc M an) (t pf Lo Hi : ℕ) (rs : List ℕ) (Lo' Hi' : ℕ) (k : kPass t an pf Lo Hi M rs Lo' Hi' = true) : Go M Lo Hi Lo' Hi' := by
  obtain ⟨c, k⟩ := nd_iff.mp k
  obtain ⟨p, k⟩ := nd_iff.mp k
  obtain ⟨eL, eH⟩ := nd_iff.mp k
  rintro x ax ⟨l, u, bl, bu, X, hX, hx⟩
  obtain ⟨A, aA, FL⟩ := lines m B a c
  obtain ⟨l', u', b1, b2, h'⟩ := m.st.pass FL aA ax bl bu hX hx m.hk m.hm m.hc rs p
  exact ⟨l', u', Nat.eq_of_beq_eq_true eL ▸ b1, Nat.eq_of_beq_eq_true eH ▸ b2, X, h', hx⟩

/-! ## The beginning: a box of the tree checker, cut at the upper bound of the products -/
/-- the ends `Lo, Hi` of the edge `e = u v` contain the interval of the box `X`, cut at `ch / cd'` -/
def tkc1 (cn cd ch cd' X Lo Hi u v e : ℕ) : Bool :=
  nd (Nat.blt (Nat.div (CertK.fld X (CertK.ix u v)) 4096) 3072) (nd
    (Nat.ble (Nat.add (Nat.mul (fe Lo e) (Nat.mul 1024 cd)) (Nat.mul 4398046511104 (Nat.mul (Nat.sub cd cn) (Nat.div (CertK.fld X (CertK.ix u v)) 4096)))) (Nat.mul 4398046511104 (Nat.mul 1024 cn)))
    (nd (or (Nat.ble (Nat.mul 4398046511104 ch) (Nat.mul (fe Hi e) cd'))
        (Nat.ble (Nat.mul 4398046511104 (Nat.mul 1024 cn)) (Nat.add (Nat.mul (fe Hi e) (Nat.mul 1024 cd)) (Nat.mul 4398046511104 (Nat.mul (Nat.sub cd cn) (Nat.mod (CertK.fld X (CertK.ix u v)) 4096))))))
      (nd (Nat.ble (fe Lo e) (fe Hi e)) (not (Nat.beq u v)))))
def tkc (cn cd ch cd' X Lo Hi : ℕ) (fs : List Fc) : Bool :=
  fs.all fun f => nd (tkc1 cn cd ch cd' X Lo Hi f.v1 f.v2 f.a) (nd (tkc1 cn cd ch cd' X Lo Hi f.v2 f.v0 f.b) (tkc1 cn cd ch cd' X Lo Hi f.v0 f.v1 f.c))

theorem tkc1_sound {cn cd ch cd' X Lo Hi u v e : ℕ} (h : tkc1 cn cd ch cd' X Lo Hi u v e = true) (h1 : cn < cd) (h1' : 0 < cd') {c0 c1 : ℝ} (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd') {t : ℝ}
    (i : InF (CertK.fld X (CertK.ix u v)) (xc c0 t)) (le : u ≠ v → t ≤ c1) : (fe Lo e : ℝ) ≤ 2 ^ 42 * t ∧ 2 ^ 42 * t ≤ fe Hi e := by
  obtain ⟨g1, h⟩ := nd_iff.mp h
  obtain ⟨g2, h⟩ := nd_iff.mp h
  obtain ⟨g3, h⟩ := nd_iff.mp h
  obtain ⟨g4, g5⟩ := nd_iff.mp h
  have g1 : CertK.fld X (CertK.ix u v) / 4096 < 3072 := Nat.le_of_ble_eq_true g1
  have g2 : fe Lo e * (1024 * cd) + 4398046511104 * ((cd - cn) * (CertK.fld X (CertK.ix u v) / 4096)) ≤ 4398046511104 * (1024 * cn) := Nat.le_of_ble_eq_true g2
  have ne : u ≠ v := fun k => by rw [k] at g5; simp at g5
  obtain ⟨i1, i2⟩ := i
  have i2 := i2.resolve_left (by omega)
  have cd0 : (0:ℝ) < cd := by exact_mod_cast (Nat.zero_le _).trans_lt h1
  have dd : (0:ℝ) < cd - cn := by have : (cn : ℝ) < cd := by exact_mod_cast h1
                                  linarith
  have ex : xc c0 t * (cd - cn) = cn - t * cd := by
    unfold xc; rw [hc]
    have : (1 : ℝ) - cn / cd ≠ 0 := by
      have : (cn : ℝ) / cd < 1 := by rw [div_lt_one cd0]; linarith
      linarith
    field_simp
  have e1 : 1024 * xc c0 t * (cd - cn) = 1024 * (cn - t * cd) := by rw [mul_assoc, ex]
  constructor
  · have g2' : (fe Lo e : ℝ) * (1024 * cd) + 4398046511104 * ((cd - cn) * ((CertK.fld X (CertK.ix u v) / 4096 : ℕ) : ℝ)) ≤ 4398046511104 * (1024 * cn) := by
      rw [← Nat.cast_sub h1.le]; exact_mod_cast g2
    have j2 := mul_le_mul_of_nonneg_right i2 dd.le
    rw [e1] at j2
    refine le_of_mul_le_mul_right ?_ (mul_pos (show (0:ℝ) < 1024 by norm_num) cd0)
    nlinarith
  · rcases (Bool.or_eq_true _ _).mp g3 with g3 | g3
    · have g3 : 4398046511104 * ch ≤ fe Hi e * cd' := Nat.le_of_ble_eq_true g3
      have g3' : 4398046511104 * (ch : ℝ) ≤ fe Hi e * cd' := by exact_mod_cast g3
      have c0' : (0:ℝ) < cd' := by exact_mod_cast h1'
      have := le ne
      rw [hc', le_div_iff₀ c0'] at this
      refine le_of_mul_le_mul_right ?_ c0'
      nlinarith
    · have g3 : 4398046511104 * (1024 * cn) ≤ fe Hi e * (1024 * cd) + 4398046511104 * ((cd - cn) * (CertK.fld X (CertK.ix u v) % 4096)) := Nat.le_of_ble_eq_true g3
      have g3' : 4398046511104 * (1024 * (cn : ℝ)) ≤ (fe Hi e : ℝ) * (1024 * cd) + 4398046511104 * ((cd - cn) * ((CertK.fld X (CertK.ix u v) % 4096 : ℕ) : ℝ)) := by
        rw [← Nat.cast_sub h1.le]; exact_mod_cast g3
      have j1 := mul_le_mul_of_nonneg_right i1 dd.le
      rw [e1] at j1
      refine le_of_mul_le_mul_right ?_ (mul_pos (show (0:ℝ) < 1024 by norm_num) cd0)
      nlinarith

variable {N : ℕ} [NeZero N]

/-- **A configuration in the box `X` with products at most `c1` has the angle sums and lies in the box `Lo, Hi`.** -/
theorem enter_box {M : Map} (hN : M.nv = N) (le : ∀ f ∈ M.fs, ∀ o < 3, f.e o < M.h) {es : List (ℕ × ℕ)} (E : Edg M.nv M.fs es) {cn cd ch cd' : ℕ} (h1 : cn < cd) (h1' : 0 < cd') {c0 c1 : ℝ}
    (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd') {t : List (Triple N)} (ht : tris N M.fs = t) {X Lo Hi : ℕ} (sL : Lo < 2 ^ (48 * M.h)) (sH : Hi < 2 ^ (48 * M.h))
    (box : (List.range M.h).all (fun e => Nat.ble (fe Lo e) (fe Hi e)) = true) (k : tkc cn cd ch cd' X Lo Hi M.fs = true) {Y : Fin N → V} {σ : Equiv.Perm (Fin N)} (s : Sep c1 Y) (r : Rz c0 t X Y σ) :
    AngS M.nv M.fs (xe es fun i => Y (σ (fin N i))) ∧ InB M.h M.fs Lo Hi (xe es fun i => Y (σ (fin N i))) := by
  subst hN ht
  obtain ⟨T, R, g, r, m, S, inx⟩ := r
  refine ⟨ang_conf E r m S, ?_⟩
  set y : ℕ → V := fun i => Y (σ (fin M.nv i)) with hy
  have bL : Bx M.h Lo (fe Lo) := ⟨by rw [lan_P]; exact TayK.eq_P sL |>.trans (TayK.P_congr fun i _ => by unfold TayK.dg fe; rw [← Nat.shiftRight_eq_div_pow]; exact (Nat.and_two_pow_sub_one_eq_mod _ 48).symm),
    fun e _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)⟩
  have bH : Bx M.h Hi (fe Hi) := ⟨by rw [lan_P]; exact TayK.eq_P sH |>.trans (TayK.P_congr fun i _ => by unfold TayK.dg fe; rw [← Nat.shiftRight_eq_div_pow]; exact (Nat.and_two_pow_sub_one_eq_mod _ 48).symm),
    fun e _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)⟩
  refine ⟨_, _, bL, bH, fun e => max (fe Lo e : ℝ) (min (fe Hi e : ℝ) (2 ^ 42 * xe es y e)), fun e he => ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩, fun f hf => ?_⟩
  · have := List.all_eq_true.mp box e (List.mem_range.mpr he)
    exact_mod_cast Nat.le_of_ble_eq_true this
  · obtain ⟨⟨h0, h1f, h2⟩, -⟩ := E f hf
    obtain ⟨xa, xb, xc'⟩ := E.x y hf
    obtain ⟨ka, k'⟩ := nd_iff.mp (List.all_eq_true.mp k f hf)
    obtain ⟨kb, kc⟩ := nd_iff.mp k'
    obtain ⟨i1, i2, i3⟩ := inx _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
    have fv : ∀ {v : ℕ}, v < M.nv → ((fin M.nv v : Fin M.nv) : ℕ) = v := fun hv => Nat.mod_eq_of_lt hv
    have ub : ∀ {u v : ℕ}, u < M.nv → v < M.nv → u ≠ v → ⟪y u, y v⟫ ≤ c1 := fun {u v} hu hv ne => by
      refine s.2 _ _ fun e => ne ?_
      have := congrArg (fun x : Fin M.nv => (x : ℕ)) (σ.injective e)
      rwa [fv hu, fv hv] at this
    dsimp only at i1 i2 i3
    rw [fv h0, fv h1f] at i1; rw [fv h1f, fv h2] at i2; rw [fv h2, fv h0] at i3
    have a1 := tkc1_sound ka h1 h1' hc hc' i2 (ub h1f h2)
    have a2 := tkc1_sound kb h1 h1' hc hc' i3 (ub h2 h0)
    have a3 := tkc1_sound kc h1 h1' hc hc' i1 (ub h0 h1f)
    have key : ∀ e : ℕ, ((fe Lo e : ℝ) ≤ 2 ^ 42 * xe es y e ∧ 2 ^ 42 * xe es y e ≤ fe Hi e) → max (fe Lo e : ℝ) (min (fe Hi e : ℝ) (2 ^ 42 * xe es y e)) = 2 ^ 42 * xe es y e := fun e h => by rw [min_eq_right h.2, max_eq_right h.1]
    intro o ho
    refine key _ ?_
    interval_cases o
    · show (fe Lo f.a : ℝ) ≤ 2 ^ 42 * xe es y f.a ∧ 2 ^ 42 * xe es y f.a ≤ (fe Hi f.a : ℝ); rw [xa]; exact a1
    · show (fe Lo f.b : ℝ) ≤ 2 ^ 42 * xe es y f.b ∧ 2 ^ 42 * xe es y f.b ≤ (fe Hi f.b : ℝ); rw [xb]; exact a2
    · show (fe Lo f.c : ℝ) ≤ 2 ^ 42 * xe es y f.c ∧ 2 ^ 42 * xe es y f.c ≤ (fe Hi f.c : ℝ); rw [xc']; exact a3

/-! ## The end: the last box lies in the neighbourhood of the reference -/
/-- is `n` the place of an edge of some face? -/
def usedE (fs : List Fc) (n : ℕ) : Bool := fs.any fun f => or (Nat.beq f.a n) (or (Nat.beq f.b n) (Nat.beq f.c n))
/-- the ends `lo, hi` lie within `dn / dd` of `tp / 10 ^ 24` -/
def closeT (tp dn dd : ℤ) (lo hi : ℕ) : Bool :=
  decide (4398046511104 * (tp * dd - dn * 1000000000000000000000000) ≤ (lo : ℤ) * (1000000000000000000000000 * dd) ∧
    (hi : ℤ) * (1000000000000000000000000 * dd) ≤ 4398046511104 * (tp * dd + dn * 1000000000000000000000000))
/-- the pair `a b` of the box is an edge, and its last interval is close to `tp / 10 ^ 24` -/
def endE (h : ℕ) (fs : List Fc) (es : List (ℕ × ℕ)) (Lo Hi : ℕ) (tp dn dd : ℤ) (a b : ℕ) : Bool :=
  (List.range h).any fun n => let q := es.getD n (0, 0)
    nd (or (nd (Nat.beq q.1 a) (Nat.beq q.2 b)) (nd (Nat.beq q.1 b) (Nat.beq q.2 a))) (nd (usedE fs n) (closeT tp dn dd (fe Lo n) (fe Hi n)))
/-- The box `Lo, Hi` lies in the neighbourhood of the reference with the edges `E`, the triangles `M'` and the inner products `tp / 10 ^ 24`: `ρ` leads from the labels of the reference to those of the map. -/
def endC (h : ℕ) (fs : List Fc) (es : List (ℕ × ℕ)) (t E' : List (Fin N × Fin N × Fin N)) (E : List (Fin N × Fin N)) (tp : Fin N → Fin N → ℤ) (dn dd : ℤ) (ρ : Fin N → Fin N) (Lo Hi : ℕ) : Bool :=
  decide (0 < dd) && decide (Function.Injective ρ) &&
  ((E'.all fun f => rotB t (ρ f.1) (ρ f.2.1) (ρ f.2.2)) || (E'.all fun f => rotB t (ρ f.2.1) (ρ f.1) (ρ f.2.2))) &&
  E.all fun e => endE h fs es Lo Hi (tp e.1 e.2) dn dd (ρ e.1) (ρ e.2)

theorem usedE_iff {fs : List Fc} {n : ℕ} (h : usedE fs n = true) : ∃ f ∈ fs, ∃ o < 3, f.e o = n := by
  obtain ⟨f, hf, k⟩ := List.any_eq_true.mp h
  refine ⟨f, hf, ?_⟩
  rcases (Bool.or_eq_true _ _).mp k with k | k
  · exact ⟨0, by norm_num, Nat.eq_of_beq_eq_true k⟩
  rcases (Bool.or_eq_true _ _).mp k with k | k
  · exact ⟨1, by norm_num, Nat.eq_of_beq_eq_true k⟩
  · exact ⟨2, by norm_num, Nat.eq_of_beq_eq_true k⟩

theorem closeT_sound {tp dn dd : ℤ} (d0 : 0 < dd) {lo hi : ℕ} (h : closeT tp dn dd lo hi = true) {x : ℝ} (l : (lo : ℝ) ≤ 2 ^ 42 * x) (u : 2 ^ 42 * x ≤ hi) : |x - (tp : ℝ) / 10 ^ 24| ≤ (dn : ℝ) / dd := by
  obtain ⟨a, b⟩ := of_decide_eq_true h
  have a' : 4398046511104 * ((tp : ℝ) * dd - dn * 1000000000000000000000000) ≤ lo * (1000000000000000000000000 * dd) := by exact_mod_cast a
  have b' : (hi : ℝ) * (1000000000000000000000000 * dd) ≤ 4398046511104 * (tp * dd + dn * 1000000000000000000000000) := by exact_mod_cast b
  have dp : (0:ℝ) < dd := by exact_mod_cast d0
  have w : (0:ℝ) < 1000000000000000000000000 * dd := by positivity
  have a1 := a'.trans (mul_le_mul_of_nonneg_right l w.le)
  have b1 := (mul_le_mul_of_nonneg_right u w.le).trans b'
  have e : x - (tp : ℝ) / 10 ^ 24 = (x * (1000000000000000000000000 * dd) - tp * dd) / (1000000000000000000000000 * dd) := by field_simp; ring
  have e2 : (dn : ℝ) / dd = dn * 1000000000000000000000000 / (1000000000000000000000000 * dd) := by field_simp
  rw [e, e2, abs_div, abs_of_pos w]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) w.le
  · nlinarith
  · nlinarith

/-- **The last box leads to the neighbourhood.** -/
theorem near_of_box {h : ℕ} {fs : List Fc} (le : ∀ f ∈ fs, ∀ o < 3, f.e o < h) {es : List (ℕ × ℕ)} {t M' : List (Triple N)} {E' : List (Fin N × Fin N)} {tp : Fin N → Fin N → ℤ} {dn dd : ℤ} {ρ : Fin N → Fin N}
    {c0 : ℝ} {X Lo Hi : ℕ} (k : endC h fs es t M' E' tp dn dd ρ Lo Hi = true) {Y : Fin N → V} {σ : Equiv.Perm (Fin N)} (r : Rz c0 t X Y σ) (b : InB h fs Lo Hi (xe es fun i => Y (σ (fin N i)))) :
    ∃ τ : Equiv.Perm (Fin N), Near E' M' (fun i j => (tp i j : ℝ) / 10 ^ 24) ((dn : ℝ) / dd) (Y ∘ τ) := by
  unfold endC at k
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at k
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := k
  have dd0 : 0 < dd := of_decide_eq_true h1
  have inj : Function.Injective ρ := of_decide_eq_true h2
  obtain ⟨T, R, g, r, m, S, -⟩ := r
  obtain ⟨l, u, bl, bu, X', hX, hx⟩ := b
  refine ⟨(Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp inj)).trans σ, fun e he => ?_, ?_⟩
  · obtain ⟨n, hn, k⟩ := List.any_eq_true.mp (h4 e he)
    obtain ⟨k1, k⟩ := nd_iff.mp k
    obtain ⟨k2, k3⟩ := nd_iff.mp k
    have hn := List.mem_range.mp hn
    obtain ⟨f, hf, o, ho, rfl⟩ := usedE_iff k2
    have w := hX _ hn
    rw [hx f hf o ho, ← fe_eq bl hn, ← fe_eq bu hn] at w
    have fv : ∀ v : Fin N, fin N (v : ℕ) = v := fun v => Fin.ext (Nat.mod_eq_of_lt v.isLt)
    have ex : xe es (fun i => Y (σ (fin N i))) (f.e o) = ⟪Y (σ (ρ e.1)), Y (σ (ρ e.2))⟫ := by
      unfold xe
      rcases (Bool.or_eq_true _ _).mp k1 with k1 | k1
      · obtain ⟨p, q⟩ := nd_iff.mp k1
        rw [Nat.eq_of_beq_eq_true p, Nat.eq_of_beq_eq_true q]; beta_reduce; rw [fv, fv]
      · obtain ⟨p, q⟩ := nd_iff.mp k1
        rw [Nat.eq_of_beq_eq_true p, Nat.eq_of_beq_eq_true q]; beta_reduce; rw [fv, fv]; exact real_inner_comm _ _
    rw [ex] at w
    exact closeT_sound dd0 k3 w.1 w.2
  · obtain ⟨e, he, o⟩ := m.ori
    rcases h3 with h3 | h3
    · refine ⟨e, he, fun f hf => ?_⟩
      have k := rotB_tri S (h3 f hf)
      have := o _ _ k.xu
      rw [k.a.next] at this; exact this
    · refine ⟨-e, by rcases he with rfl | rfl <;> norm_num, fun f hf => ?_⟩
      have k := rotB_tri S (h3 f hf)
      have := o _ _ k.xu
      rw [k.a.next] at this
      show 0 < -e * det3 (Y (σ (ρ f.1))) (Y (σ (ρ f.2.1))) (Y (σ (ρ f.2.2)))
      have q : det3 (Y (σ (ρ f.1))) (Y (σ (ρ f.2.1))) (Y (σ (ρ f.2.2))) = - det3 (Y (σ (ρ f.2.1))) (Y (σ (ρ f.1))) (Y (σ (ρ f.2.2))) := by unfold det3; ring
      rw [q]; linarith

/-- **From a box of the tree to the neighbourhood of the reference, by cubic passes only.** `c1`: upper bound of the best value, `X`: the box, `Lo, Hi`: the first box of the passes, `Lo', Hi'`: the last one. -/
theorem near_of_go {M : Map} (hN : M.nv = N) (le : ∀ f ∈ M.fs, ∀ o < 3, f.e o < M.h) {es : List (ℕ × ℕ)} (E : Edg M.nv M.fs es) {cn cd ch cd' : ℕ} (h1 : cn < cd) (h1' : 0 < cd') {c0 c1 : ℝ}
    (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd') {t : List (Triple N)} (ht : tris N M.fs = t) {X Lo Hi Lo' Hi' : ℕ} (sL : Lo < 2 ^ (48 * M.h)) (sH : Hi < 2 ^ (48 * M.h))
    (box : (List.range M.h).all (fun e => Nat.ble (fe Lo e) (fe Hi e)) = true) (k : tkc cn cd ch cd' X Lo Hi M.fs = true) (g : Go M Lo Hi Lo' Hi')
    {M' : List (Triple N)} {E' : List (Fin N × Fin N)} {tp : Fin N → Fin N → ℤ} {dn dd : ℤ} {ρ : Fin N → Fin N} (l : endC M.h M.fs es t M' E' tp dn dd ρ Lo' Hi' = true)
    {pr : Fin N → Fin N → ℝ} (hp : ∀ i j, pr i j = (tp i j : ℝ) / 10 ^ 24) {del : ℝ} (hd : del = (dn : ℝ) / dd)
    (Y : Fin N → V) (σ : Equiv.Perm (Fin N)) (s : Sep c1 Y) (r : Rz c0 t X Y σ) : ∃ τ : Equiv.Perm (Fin N), Near E' M' pr del (Y ∘ τ) := by
  obtain ⟨a, b⟩ := enter_box hN le E h1 h1' hc hc' ht sL sH box k s r
  obtain rfl : pr = fun i j => (tp i j : ℝ) / 10 ^ 24 := funext fun i => funext fun j => hp i j
  rw [hd]
  exact near_of_box le l r (g _ a b)

/-- **The field `near` of the main theorem from a tree of boxes whose last box is `X`.** -/
theorem near_of_leaf {E' : List (Fin N × Fin N)} {t M' : List (Triple N)} {pr : Fin N → Fin N → ℝ} {del c0 c1 : ℝ} {B X : ℕ} (h1 : c0 < 1) (same : CertK.Same M' t) (root : CertK.rootOK N B = true)
    (i : CertK.Into c0 t B [X]) (good : ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c1 Y → Rz c0 t X Y σ → ∃ τ : Equiv.Perm (Fin N), Near E' M' pr del (Y ∘ τ)) {c : ℝ} (cc : c ≤ c0) (cc' : c ≤ c1) :
    SNear c0 c E' M' pr del :=
  Loc.K.near_of_into' h1 same root i cc fun B' hB Y σ s r => good Y σ (s.mono cc') (by rwa [List.mem_singleton.mp hB] at r)
end Tammes.Cub
#print axioms Tammes.Cub.near_of_go
#print axioms Tammes.Cub.near_of_leaf
