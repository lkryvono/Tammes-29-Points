import Tammes.WgtClsK
import Tammes.WgtStar
import Tammes.StarSlack

/-! # Prices of weighted stars for one class of degrees (worker B)

`row_ok`: the price of one word, `star_one`: every star has a row, `wslack`: the prices of all stars of a class in the form of the search (`StarsP`). -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
open WgtK (Wg Wo Wc Wp)

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {p : Fin nv → Fin nv → ℝ} {I : Fin nv → ℝ} {gf : Fin nv → Fin nv → ℝ} {go : Fin nv → Fin nv → Fin nv → ℝ}

theorem Fw_flip (r : T.Regular) (c : Cost T p) {p' : Fin nv → Fin nv → ℝ} (h : ∀ x u, T.edge x u → p' x u = p u x) (gs : ∀ v x y, go v x y = go v y x) (v : Fin nv) :
    Fw (Wide.flip T) p' I gf go v = Fw T p I gf go v := by
  unfold Fw
  rw [st_flip r c h, flip_nbr, sum_add_distrib, sum_add_distrib]
  congr 2
  · rw [← nbr_next r v fun x => go v x ((Wide.flip T).turn v x) * p' ((Wide.flip T).turn v x) x]
    refine sum_congr rfl fun x hx => ?_
    have t := r.corner (mem_nbr.mp hx)
    show go v (T.turn v x) (T.turn (T.turn v x) v) * p' (T.turn (T.turn v x) v) (T.turn v x) = _
    rw [t.c.next, h _ _ t.uy, gs]
  · refine sum_congr rfl fun x hx => ?_
    have e := mem_nbr.mp hx
    have t := r.corner e
    have t' := r.corner (r.rev e)
    rw [st_flip r c h]
    show gf v x * (st T p x - p' v x - p' x v - p' (T.turn x v) x - p' x (T.turn v x)) = _
    rw [h _ _ e, h _ _ (r.rev e), h _ _ t'.yx, h _ _ t.uy]; ring

/-! ### The weights by degrees -/
variable (T) (G : Wg)
def wO (v x y : Fin nv) : ℝ := (WgtK.go G (cd T v) (cd T x) (cd T y) : ℕ)
def wF (v x : Fin nv) : ℝ := (WgtK.gf G (cd T v) (cd T x) : ℕ)
def wU (v x y : Fin nv) : ℝ := ((WgtK.gu G (cd T v) (cd T x) (cd T y) : ℕ) - 1099511627776) / 2
/-- the weighted cost of the star of `v` with the weight `i` of the faces at `v` -/
def Sf (p : Fin nv → Fin nv → ℝ) (i : ℝ) (v : Fin nv) : ℝ := Fw T p (fun _ => i) (wF T G) (wO T G) v
variable {T G}
theorem wg_ok (h : G.ok = true) {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) : WgtK.go G a b c = WgtK.go G a c b ∧ WgtK.gu G a b c + (WgtK.gu G b c a + WgtK.gu G c a b) = 3298534883328 := by
  obtain ⟨h1, h2⟩ := and2_iff.mp (all_iff.mp (all_iff.mp (all_iff.mp h _ ha) _ hb) _ hc)
  exact ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
theorem cd_lt (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (v : Fin nv) : cd T v < 4 := by have := reg v; unfold cd; omega
theorem wO_symm (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (h : G.ok = true) (v x y : Fin nv) : wO T G v x y = wO T G v y x := by
  unfold wO; rw [(wg_ok h (cd_lt reg v) (cd_lt reg x) (cd_lt reg y)).1]
theorem wU_zero (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (h : G.ok = true) (x y z : Fin nv) : wU T G x y z + wU T G y z x + wU T G z x y = 0 := by
  have := (wg_ok h (cd_lt reg x) (cd_lt reg y) (cd_lt reg z)).2
  have : ((WgtK.gu G (cd T x) (cd T y) (cd T z) + (WgtK.gu G (cd T y) (cd T z) (cd T x) + WgtK.gu G (cd T z) (cd T x) (cd T y)) : ℕ) : ℝ) = 3298534883328 := by rw [this]; norm_num
  push_cast at this
  unfold wU; linarith

/-- the letters of a word -/
theorem wd_nth (r : T.Regular) {v u : Fin nv} (e : T.edge v u) (i : ℕ) : cd T (lk T v u i) = nth (wd T v u) (i % (T.nbr v).card) := by
  have d0 : 0 < (T.nbr v).card := by have := r.degree v; omega
  rw [lk_mod r e, nth_eq, List.getD_eq_getElem _ _ (by rw [wd_len]; exact Nat.mod_lt _ d0)]
  simp only [wd, List.getElem_map, List.getElem_range]

/-- the weights at a corner of the star -/
theorem corner_ok (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {v u : Fin nv} (e : T.edge v u) {al : ℕ} (h : WgtK.corners G (cd T v) al (wd T v u) = true) (x : Fin nv) (hx : T.edge v x) :
    Cw T (fun _ => (al : ℝ)) (wF T G) (wO T G) v x ≤ G.K + wU T G v x (T.turn v x) := by
  have hD : Nat.add (cd T v) 4 = (T.nbr v).card := by have := reg v; unfold cd; show (T.nbr v).card - 4 + 4 = _; omega
  unfold WgtK.corners at h
  simp only [fast_force, hD] at h
  set D := (T.nbr v).card with hDd
  have D4 : 4 ≤ D := (reg v).1
  obtain ⟨i, hi, rfl⟩ : ∃ i < D, x = lk T v u i := by
    have hx : x ∈ (range D).image (lk T v u) := by
      rw [show (range D).image (lk T v u) = T.nbr v from ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) e]; exact mem_nbr.mpr hx
    obtain ⟨j, hj, h⟩ := mem_image.mp hx
    exact ⟨j, mem_range.mp hj, h.symm⟩
  have h := all_iff.mp h i hi
  unfold WgtK.corner at h
  simp only [fast_force] at h
  have h := Nat.le_of_ble_eq_true h
  have a0 : nth (wd T v u) i = cd T (lk T v u i) := by rw [wd_nth r e, ← hDd, Nat.mod_eq_of_lt hi]
  have a1 : nth (wd T v u) (Nat.mod (Nat.add i 1) D) = cd T (lk T v u (i + 1)) := (wd_nth r e (i + 1)).symm
  have a2 : nth (wd T v u) (Nat.mod (Nat.add i 2) D) = cd T (lk T v u (i + 2)) := (wd_nth r e (i + 2)).symm
  have a3 : nth (wd T v u) (Nat.mod (Nat.add i (Nat.sub D 1)) D) = cd T (T.turn (lk T v u i) v) := by
    have a : nth (wd T v u) (Nat.mod (Nat.add i (Nat.sub D 1)) D) = cd T (lk T v u (i + (D - 1))) := (wd_nth r e _).symm
    have b : T.turn (lk T v u (i + (D - 1) + 1)) v = lk T v u (i + (D - 1)) := by rw [lk_succ]; exact (r.corner (lk_edge r e _)).c.next
    rw [a, ← b, show i + (D - 1) + 1 = i + D by omega, hDd, lk_card r e]
  rw [a0, a1, a2, a3] at h
  set S := cnt (fun x => WgtK.gf G x (cd T v)) (wd T v u) with hS
  have s : (S : ℝ) = ∑ z ∈ T.nbr v, wF T G z v := by rw [hS, cnt_wd r e]; rfl
  have h : ((2 * (al + S) + 1099511627776 + (WgtK.go G (cd T (T.turn (lk T v u i) v)) (cd T v) (cd T (lk T v u i)) + WgtK.go G (cd T (lk T v u (i + 2))) (cd T v) (cd T (lk T v u (i + 1)))) : ℕ) : ℝ)
      ≤ ((2 * G.K + WgtK.gu G (cd T v) (cd T (lk T v u i)) (cd T (lk T v u (i + 1))) + 2 * (WgtK.gf G (cd T (T.turn (lk T v u i) v)) (cd T v) + WgtK.gf G (cd T (lk T v u i)) (cd T v)
        + (WgtK.gf G (cd T (lk T v u (i + 1))) (cd T v) + WgtK.gf G (cd T (lk T v u (i + 2))) (cd T v))) : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at h
  unfold Cw
  rw [← s, ← lk_succ, ← lk_succ]
  unfold wF wO wU
  linarith

/-! ### One row -/
/-- the price of a row holds for every hull -/
def RowW (c0 : ℝ) (nv : ℕ) (W : Wp) (G : Wg) (r : Wo) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g W.q 0 (mark T) → Cost T (pc T c0 R g (pw W)) →
  ∀ v u, T.edge v u → Word T v u r.w → (r.s : ℝ) ≤ Sf T G (pc T c0 R g (pw W)) r.al v
theorem row_ok {m : ℕ} {l d' : List ℕ} {L : List BoxK.Bb} {W : Wp} (B : BoxK.Good c0 m l d' L) {d : ℕ} {r : Wo} {t : BoxK.Tr BoxK.Lr} (k : WgtK.woOK G d r = true) (h : WgtK.ringOK W L r.w r.be r.ga r.al r.s t = true) :
    RowW c0 nv W G r := by
  intro T Y R g H C v u e hw
  have := ring_wgt B H h e hw
  unfold WgtK.woOK at k
  simp only [and2_iff, all_iff, fast_force] at k
  obtain ⟨k0, k1, -⟩ := k
  have k0 : lng r.w = d + 4 := Nat.eq_of_beq_eq_true k0
  rw [len_eq] at k0
  have cl (i : ℕ) (hi : i < d + 4) : nth r.w i = cd T (lk T v u i) := by
    have := hw.2 i (by omega)
    unfold cd; rw [this, nth_eq]; rfl
  have cn (i : ℕ) : nth r.w (Nat.mod (Nat.add i 1) (Nat.add d 4)) = cd T (lk T v u (i + 1)) := by
    rw [lk_mod H.r e, hw.1, k0]; exact cl _ (Nat.mod_lt _ (Nat.succ_pos _))
  have cv : cd T v = d := by unfold cd; rw [hw.1, k0]; rfl
  refine this.trans (le_of_eq (Wr_eq H.r C e hw rfl (fun i hi => ?_) (fun i hi => ?_)))
  · have := Nat.eq_of_beq_eq_true (k1 i (by show i < d + 4; omega)).1
    rw [cl i (by omega), cn i] at this
    unfold wO; rw [this, cv]
  · have := Nat.eq_of_beq_eq_true (k1 i (by show i < d + 4; omega)).2
    rw [cl i (by omega)] at this
    unfold wF; rw [this, cv]

/-- a turn or a mirror image of a word: the word itself around another neighbour, here or in the mirror image -/
theorem turn_back (r : T.Regular) (d0 : ∀ v, 0 < (T.nbr v).card) {v u : Fin nv} (e : T.edge v u) {w : List ℕ} (z : Turn (wd T v u) w) :
    (∃ u', T.edge v u' ∧ wd T v u' = w) ∨ ∃ u', T.edge v u' ∧ wd T v (T.turn v u') = w.reverse := by
  have key : ∀ (w' : List ℕ) (k : ℕ), wd T v u = w'.rotate k → ∃ u', T.edge v u' ∧ wd T v u' = w' := by
    intro w' k z
    have l : w'.length = (T.nbr v).card := by rw [← wd_len v u, z, List.length_rotate]
    have p0 := d0 v
    refine ⟨lk T v u ((T.nbr v).card - k % (T.nbr v).card), lk_edge r e _, ?_⟩
    rw [wd_rotate r e, z, List.rotate_rotate, ← List.rotate_mod, ← l]
    have := Nat.mod_lt k (show 0 < w'.length by omega)
    have h0 : (k + (w'.length - k % w'.length)) % w'.length = 0 := by
      have a := Nat.mod_add_div k w'.length
      have b : k + (w'.length - k % w'.length) = w'.length * (k / w'.length + 1) := by rw [Nat.mul_add]; omega
      rw [b]; exact Nat.mul_mod_right _ _
    rw [h0, List.rotate_zero]
  obtain ⟨k, z | z⟩ := z
  · exact .inl (key _ k z)
  · obtain ⟨u', e', z⟩ := key _ k z
    have t := r.corner (r.rev e')
    exact .inr ⟨_, t.uy, by rw [t.b.next]; exact z⟩

theorem rowW_turn {W : Wp} {r : Wo} (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (o : G.ok = true) (h : RowW c0 nv W G r) (H : Hyp T c0 Y R g W.q 0 (mark T)) (C : Cost T (pc T c0 R g (pw W)))
    (C' : Cost (Wide.flip T) (pc (Wide.flip T) c0 (fun x u => R u x) (fun x u => g u x) (pw W))) {v u : Fin nv} (e : T.edge v u) (z : Turn (wd T v u) r.w) :
    (r.s : ℝ) ≤ Sf T G (pc T c0 R g (pw W)) r.al v := by
  rcases turn_back H.r (fun v => by have := reg v; omega) e z with ⟨u', e', z⟩ | ⟨u', e', z⟩
  · exact h T Y R g H C v u' e' (wd_word (fun v => (reg v).1) z)
  · have f := wd_flip H.r e'
    rw [z, List.reverse_reverse] at f
    have := h (Wide.flip T) Y _ _ H.flip C' v u' e' (wd_word (T := Wide.flip T) (fun v => (reg v).1) f)
    refine this.trans (le_of_eq ?_)
    exact Fw_flip H.r C (fun x u k => cost_flip (P := pw W) H k) (wO_symm reg o) v

end Tammes.Star
