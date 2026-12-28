import Tammes.WgtCls

/-! # Prices of weighted stars for one class of degrees (worker B), second part -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
open WgtK (Wg Wo Wc Wp)

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {p : Fin nv → Fin nv → ℝ} {G : Wg} {W : Wp} {V0 : Vl}

/-! ### Every star has a row -/
theorem orb_le {t s d : ℕ} {f : ℕ → Bool} (d0 : 0 < d) : ∀ {n : ℕ} {w : List ℕ} {mm : ℕ}, w.length = d → (∀ a ∈ w, a < 4) → orb t s (4 ^ (d - 1)) n (cod w) mm f = true →
    (∀ k < n, f40 t (cod (w.rotate k)) ≤ s) ∧ ∃ mm', f mm' = true
  | 0, w, mm, _, _, h => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), mm, h⟩
  | n + 1, w, mm, wl, w4, h => by
    have h : and2 (Nat.ble (f40 t (cod w)) s) (force (Nat.lor mm (Nat.shiftLeft 1 (cod w))) fun mm => force (Nat.add (Nat.div (cod w) 4) (Nat.mul (4 ^ (d - 1)) (Nat.mod (cod w) 4))) fun c =>
      orb t s (4 ^ (d - 1)) n c mm f) = true := h
    simp only [fast_force, and2_iff] at h
    obtain ⟨h1, h⟩ := h
    have e : Nat.add (Nat.div (cod w) 4) (Nat.mul (4 ^ (d - 1)) (Nat.mod (cod w) 4)) = cod (w.rotate 1) := by rw [← cod_turn w4 (by omega), wl]; rfl
    rw [e] at h
    obtain ⟨a, b⟩ := orb_le d0 (w := w.rotate 1) (by rw [List.length_rotate, wl]) (fun a ha => w4 a (List.mem_rotate.mp ha)) h
    refine ⟨fun k hk => ?_, b⟩
    rcases k with _ | k
    · rw [List.rotate_zero]; exact Nat.le_of_ble_eq_true h1
    · have := a k (by omega); rwa [List.rotate_rotate, Nat.add_comm] at this
theorem cov1_le {t d : ℕ} {f : ℕ → Bool} (d0 : 0 < d) {r : Rw} {mm : ℕ} (h : cov1 t (4 ^ (d - 1)) d r mm f = true) : (∀ z, Turn z r.w → f40 t (cod z) ≤ r.s) ∧ ∃ mm', f mm' = true := by
  unfold cov1 at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  have wl : r.w.length = d := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true h1
  have w4 := small4_iff h2
  obtain ⟨a, mm', h⟩ := orb_le d0 wl w4 h
  have e : codr r.w 0 = cod r.w.reverse := by have := codr_eq r.w []; rwa [List.append_nil] at this
  rw [e] at h
  obtain ⟨b, c⟩ := orb_le d0 (by rw [List.length_reverse, wl]) (fun a ha => w4 a (List.mem_reverse.mp ha)) h
  refine ⟨fun z hz => ?_, c⟩
  obtain ⟨k, rfl | rfl⟩ := hz
  · rw [← List.rotate_mod, wl]; exact a _ (Nat.mod_lt _ d0)
  · rw [← List.rotate_mod, List.length_reverse, wl]; exact b _ (Nat.mod_lt _ d0)
theorem covL_le {t d : ℕ} {f : ℕ → Bool} (d0 : 0 < d) : ∀ {l : List Rw} {mm : ℕ}, covL t (4 ^ (d - 1)) d l mm f = true → (∀ r ∈ l, ∀ z, Turn z r.w → f40 t (cod z) ≤ r.s) ∧ ∃ mm', f mm' = true
  | [], mm, h => ⟨fun _ h => absurd h List.not_mem_nil, mm, h⟩
  | r :: l, mm, h => by
    have h : cov1 t (4 ^ (d - 1)) d r mm (fun mm => covL t (4 ^ (d - 1)) d l mm f) = true := h
    obtain ⟨a, mm', h⟩ := cov1_le d0 h
    obtain ⟨b, c⟩ := covL_le d0 h
    exact ⟨List.forall_mem_cons.mpr ⟨a, b⟩, c⟩
theorem covLL_le {t d : ℕ} {f : ℕ → Bool} (d0 : 0 < d) : ∀ {l : List (List Rw)} {mm : ℕ}, covLL t (4 ^ (d - 1)) d l mm f = true → ∀ l' ∈ l, ∀ r ∈ l', ∀ z, Turn z r.w → f40 t (cod z) ≤ r.s
  | [], mm, h => fun _ h => absurd h List.not_mem_nil
  | r :: l, mm, h => by
    have h : covL t (4 ^ (d - 1)) d r mm (fun mm => covLL t (4 ^ (d - 1)) d l mm f) = true := h
    obtain ⟨a, mm', h⟩ := covL_le d0 h
    exact List.forall_mem_cons.mpr ⟨a, covLL_le d0 h⟩

/-- the number of the letters 0 -/
def one (x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun _ _ => 0) x
theorem zeros_eq : ∀ w : List ℕ, (∀ a ∈ w, a < 4) → WgtK.zeros w.length (cod w) = cnt one w
  | [], _ => rfl
  | a :: w, h => by
    have h0 := h a (by simp)
    have ih := zeros_eq w fun x hx => h x (by simp [hx])
    have e : WgtK.zeros (a :: w).length (cod (a :: w)) = one (cod (a :: w) % 4) + WgtK.zeros w.length (cod (a :: w) / 4) := rfl
    rw [e, cod_cons, show (a + 4 * cod w) % 4 = a by omega, show (a + 4 * cod w) / 4 = cod w by omega, ih]; rfl

theorem covWg_ok {T0 B t D : ℕ} {l : List (List Wo)} (d0 : 0 < D) (h : WgtK.covW T0 B t (4 ^ (D - 1)) D l = true) {z : List ℕ} (zl : z.length = D) (z4 : ∀ a ∈ z, a < 4)
    (b : ¬ B < f40 T0 (cod z)) (m : ¬ D ≤ cnt one z + 1) : ∃ l' ∈ l, ∃ r ∈ l', Turn z r.w ∧ ∀ z', Turn z' r.w → f40 t (cod z') ≤ r.s := by
  unfold WgtK.covW at h
  have le := covLL_le d0 h
  obtain ⟨mm, M, h⟩ := covLL_ok (Q := fun z _ => ∃ l' ∈ l.map (fun l => l.map WgtK.toRw), ∃ r ∈ l', Turn z r.w) d0 (fun l' hl r hr z tz => ⟨l', hl, r, hr, tz⟩) (mm := 0) (fun z _ _ h => by simp at h) h
  have lt := cod_lt z4
  rw [zl, show D = D - 1 + 1 by omega, pow_succ] at lt
  unfold WgtK.rest at h
  have h := all_iff.mp (all_iff.mp h (cod z / 4) (by omega)) (cod z % 4) (Nat.mod_lt _ (by norm_num))
  rw [fast_force, show Nat.add (Nat.mul 4 (cod z / 4)) (cod z % 4) = cod z from Nat.div_add_mod _ _] at h
  cases k : Nat.testBit mm (cod z) with
  | true =>
    obtain ⟨s, -, l', hl, r, hr, tz⟩ := M z zl z4 k
    obtain ⟨l0, h0, rfl⟩ := List.mem_map.mp hl
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact ⟨l0, h0, r0, hr0, tz, le _ hl _ hr⟩
  | false =>
    rw [k] at h
    rcases orT_or h with h | h
    · exact absurd (Nat.le_of_ble_eq_true h) b
    · have h : D ≤ WgtK.zeros D (cod z) + 1 := Nat.le_of_ble_eq_true h
      rw [← zl, zeros_eq z z4, zl] at h
      exact absurd h m

/-- all rows of a table of weighted stars hold; `V0` the bounds of the ordinary stars, `B` the budget of their cost -/
structure WOk (c0 : ℝ) (nv : ℕ) (W : Wp) (G : Wg) (V0 : Vl) (B : ℕ) : Prop where
  ok : G.ok = true
  rows : ∀ d < 4, ∃ l : List (List Wo), WgtK.covW (V0.R d) B (G.V.R d) (4 ^ (d + 4 - 1)) (d + 4) l = true ∧ ∀ l' ∈ l, ∀ r ∈ l', WgtK.woOK G d r = true ∧ RowW c0 nv W G r

theorem mixed_cnt (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (mx : Mixed T) {v u : Fin nv} (k : T.edge v u) : ¬ (T.nbr v).card ≤ cnt one (wd T v u) + 1 := by
  intro h
  have q := cnt_wd r k one
  have q' : ∑ x ∈ T.nbr v, (one (cd T x) : ℝ) = (((T.nbr v).filter fun x => (T.nbr x).card = 4).card : ℕ) := by
    rw [card_filter]; push_cast
    refine sum_congr rfl fun x _ => ?_
    have := reg x
    by_cases z : (T.nbr x).card = 4
    · rw [if_pos z, show cd T x = 0 by unfold cd; omega]; simp [one]
    · rw [if_neg z, show cd T x = ((T.nbr x).card - 5) + 1 by unfold cd; omega]; simp [one]
  rw [q'] at q
  have := Nat.cast_injective q
  have := mx v
  omega

/-- **Every star has a row**: a weight of the faces at `v` with the prices of all its words and the weights at all its corners -/
theorem star_one (O : WOk c0 nv W G V0 B) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (mx : Mixed T) (H : Hyp T c0 Y R g W.q 0 (mark T)) (C : Cost T (pc T c0 R g (pw W)))
    (C' : Cost (Wide.flip T) (pc (Wide.flip T) c0 (fun x u => R u x) (fun x u => g u x) (pw W))) (v : Fin nv) (b : ∀ u, T.edge v u → f40 (V0.R (cd T v)) (cod (wd T v u)) ≤ B) :
    ∃ al : ℕ, (∀ u, T.edge v u → (f40 (G.V.R (cd T v)) (cod (wd T v u)) : ℝ) ≤ Sf T G (pc T c0 R g (pw W)) al v) ∧
      ∀ x, T.edge v x → Cw T (fun _ => (al : ℝ)) (wF T G) (wO T G) v x ≤ G.K + wU T G v x (T.turn v x) := by
  have hD : cd T v + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
  obtain ⟨u0, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by omega)
  have e0 := mem_nbr.mp hu
  obtain ⟨l, h, hl⟩ := O.rows _ (cd_lt reg v)
  have z4 (u) : ∀ a ∈ wd T v u, a < 4 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact cd_lt reg _
  obtain ⟨l', hl', r, hr, tz, le⟩ := covWg_ok (by omega) h (z := wd T v u0) (by rw [wd_len, hD]) (z4 u0) (Nat.not_lt.mpr (b u0 e0)) (by rw [hD]; exact mixed_cnt H.r reg mx e0)
  obtain ⟨k, hr⟩ := hl l' hl' r hr
  refine ⟨r.al, fun u e => ?_, ?_⟩
  · have t : Turn (wd T v u) r.w := by
      have hx : u ∈ (range (T.nbr v).card).image (lk T v u0) := by
        rw [show (range (T.nbr v).card).image (lk T v u0) = T.nbr v from ringAt_image (T := Wide.flip T) (Wide.flip_regular H.r H.r.pure) e0]; exact mem_nbr.mpr e
      obtain ⟨j, -, rfl⟩ := mem_image.mp hx
      rw [wd_rotate H.r e0]
      obtain ⟨k, z | z⟩ := tz
      · exact ⟨k + j, .inl (by rw [z, List.rotate_rotate])⟩
      · exact ⟨k + j, .inr (by rw [z, List.rotate_rotate])⟩
    exact (Nat.cast_le.mpr (le _ t)).trans (rowW_turn reg O.ok hr H C C' e t)
  · unfold WgtK.woOK at k
    simp only [and2_iff] at k
    rcases turn_back H.r (fun v => by have := reg v; omega) e0 tz with ⟨u', e', z⟩ | ⟨u', e', z⟩
    · exact corner_ok H.r reg e' (by rw [z]; exact k.2.2.1)
    · exact corner_ok H.r reg (H.r.rev (H.r.corner e').yx) (by rw [z]; exact k.2.2.2)

/-! ### One class -/
def wW (T : Atlas nv) (C : Wc) (v x y : Fin nv) : ℝ := (f64 C.w (16 * cd T v + (4 * cd T x + cd T y)) : ℕ) - 1099511627776
theorem wW_zero (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {C : Wc} (h : C.sym = true) (x y z : Fin nv) : wW T C x y z + wW T C y z x + wW T C z x y = 0 := by
  have h := all_iff.mp (all_iff.mp (all_iff.mp h _ (cd_lt reg x)) _ (cd_lt reg y)) _ (cd_lt reg z)
  have : f64 C.w (16 * cd T x + (4 * cd T y + cd T z)) + (f64 C.w (16 * cd T y + (4 * cd T z + cd T x)) + f64 C.w (16 * cd T z + (4 * cd T x + cd T y))) = 3298534883328 := Nat.eq_of_beq_eq_true h
  have : ((f64 C.w (16 * cd T x + (4 * cd T y + cd T z)) + (f64 C.w (16 * cd T y + (4 * cd T z + cd T x)) + f64 C.w (16 * cd T z + (4 * cd T x + cd T y))) : ℕ) : ℝ) = 3298534883328 := by rw [this]; norm_num
  push_cast at this
  unfold wW; linarith

theorem cyc_wd (r : T.Regular) {v u : Fin nv} (e : T.edge v u) (f : ℕ → ℕ → ℕ) : ((WgtK.cyc f (wd T v u) : ℕ) : ℝ) = ∑ x ∈ T.nbr v, (f (cd T x) (cd T (T.turn v x)) : ℝ) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ (T.nbr v).card by have := r.degree v; omega)
  let F : ℕ → ℕ := fun i => cd T (lk T v u i)
  have per : F (n + 1) = F 0 := by show cd T (lk T v u _) = _; rw [← hn, lk_card0 r e]; rfl
  have ew : wd T v u = F 0 :: (List.range n).map fun i => F (0 + 1 + i) := by
    show (List.range (T.nbr v).card).map F = _
    rw [hn, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp]; congr 1; omega
  have a : WgtK.cyc f (wd T v u) = sp f ((List.range (n + 1)).map fun i => F (0 + 1 + i)) (F 0) := by
    rw [ew]
    show sp f (app ((List.range n).map fun i => F (0 + 1 + i)) [F 0]) (F 0) = _
    rw [app_eq, List.range_succ, List.map_append, List.map_cons, List.map_nil, show 0 + 1 + n = n + 1 by omega, per]
  rw [a, sp_map, sum_lk r e, hn]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.zero_add, ← lk_succ]

theorem pick_leaf (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {n0 n1 n2 n3 : ℕ} (n : Wide.Counts T [n0, n1, n2, n3]) {F : ℕ → ℕ → List ℕ → Bool}
    (h : pick (fun d => words (F d (Nat.add d 4)) (Nat.add d 4) []) n0 n1 n2 n3 = true) {v u : Fin nv} (k : T.edge v u) : F (cd T v) (cd T v + 4) (wd T v u) = true := by
  have hD : cd T v + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
  have F1 : Wide.Star4.Fits n0 n1 n2 n3 (cd T v :: wd T v u) := Wide.Star4.fits_star (T := Wide.flip T) (Wide.flip_regular r r.pure) reg n k
  have F' : Wide.Star4.Fits n0 n1 n2 n3 (cd T v :: (wd T v u).reverse) := by
    obtain ⟨a, b0, b1, b2, b3⟩ := F1
    have c (x : ℕ) : (cd T v :: (wd T v u).reverse).count x = (cd T v :: wd T v u).count x := by rw [List.count_cons, List.count_cons, List.count_reverse]
    exact ⟨fun d hd => a d (by simpa using hd), by rw [c]; exact b0, by rw [c]; exact b1, by rw [c]; exact b2, by rw [c]; exact b3⟩
  obtain ⟨m0, m1, m2, m3, h, F2⟩ := Wide.Star4.pick_ok (k := fun d => words (F d (Nat.add d 4)) (Nat.add d 4) []) h F'
  have h : words (F (cd T v) (cd T v + 4)) (cd T v + 4) [] m0 m1 m2 m3 = true := h
  have len : cd T v + 4 = (wd T v u).reverse.length := by rw [List.length_reverse, wd_len, hD]
  have h' : words (F (cd T v) (cd T v + 4)) (wd T v u).reverse.length [] m0 m1 m2 m3 = true := by rw [← len]; exact h
  have := words_ok h' F2
  rwa [List.reverse_reverse, List.append_nil] at this

/-- **The prices of a class.** -/
theorem wcls_ok (O : WOk c0 nv W G V0 B) (H : Hyp T c0 Y R g W.q 0 (mark T)) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (mx : Mixed T) {n0 n1 n2 n3 : ℕ} (n : Wide.Counts T [n0, n1, n2, n3])
    (Cp : Cost T (pc T c0 R g (pw W))) (C' : Cost (Wide.flip T) (pc (Wide.flip T) c0 (fun x u => R u x) (fun x u => g u x) (pw W)))
    (b : ∀ v u, T.edge v u → f40 (V0.R (cd T v)) (cod (wd T v u)) ≤ B) {B1 m : ℕ} (hB : ds T (pc T c0 R g (pw W)) ≤ 3 * B1) {C : Wc} (sy : C.sym = true) (fin : C.fin G.K B1 m n0 n1 n2 n3 = true)
    {e : ℕ → ℕ → ℕ} (h : WgtK.wcls G V0 B C e n0 n1 n2 n3 = true) :
    C.Z ≠ 0 ∧ ∃ s : Fin nv → ℕ, ∑ v, s v ≤ m ∧ ∀ v u, T.edge v u → e (T.nbr v).card (num5 (wd T v u) 0) ≤ s v ∧ e (T.nbr v).card (num5r (wd T v u)) ≤ s v := by
  have r := H.r
  choose al hal hco using fun v => star_one O reg mx H Cp C' v (b v)
  let val : Fin nv → ℝ := fun v => C.lam * (Fw T (pc T c0 R g (pw W)) (fun v => (al v : ℝ)) (wF T G) (wO T G) v + ∑ x ∈ T.nbr v, wW T C v x (T.turn v x)) + fw C.N (cd T v) - fw C.P (cd T v)
  have key (v u) (k : T.edge v u) : (C.Z : ℝ) * e (T.nbr v).card (num5 (wd T v u) 0) ≤ val v ∧ (C.Z : ℝ) * e (T.nbr v).card (num5r (wd T v u)) ≤ val v := by
    have hD : cd T v + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
    have h := pick_leaf r reg n (F := fun d D => WgtK.wleaf G V0 B C (e D) d D) h k
    unfold WgtK.wleaf at h
    simp only [fast_force] at h
    rw [hD] at h
    rcases orT_or h with h | h
    · exact absurd (Nat.le_of_ble_eq_true h) (mixed_cnt r reg mx k)
    rcases orT_or h with h | h
    · exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_lt.mpr (b v u k))
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have q := cyc_wd r k fun a b => f64 C.w (Nat.add (Nat.mul 16 (cd T v)) (Nat.add (Nat.mul 4 a) b))
    set S := WgtK.cyc (fun a b => f64 C.w (Nat.add (Nat.mul 16 (cd T v)) (Nat.add (Nat.mul 4 a) b))) (wd T v u) with hS
    have q : (S : ℝ) = ∑ x ∈ T.nbr v, wW T C v x (T.turn v x) + (T.nbr v).card * 1099511627776 := by
      rw [q]; unfold wW; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      show ∑ x ∈ T.nbr v, ((f64 C.w (16 * cd T v + (4 * cd T x + cd T (T.turn v x))) : ℕ) : ℝ) = _; ring
    have h1 : C.lam * ((T.nbr v).card * 1099511627776) + fw C.P (cd T v) + C.Z * e (T.nbr v).card (num5 (wd T v u) 0) ≤ C.lam * (f40 (G.V.R (cd T v)) (cod (wd T v u)) + S) + fw C.N (cd T v) := Nat.le_of_ble_eq_true h1
    have h2 : C.lam * ((T.nbr v).card * 1099511627776) + fw C.P (cd T v) + C.Z * e (T.nbr v).card (num5r (wd T v u)) ≤ C.lam * (f40 (G.V.R (cd T v)) (cod (wd T v u)) + S) + fw C.N (cd T v) := Nat.le_of_ble_eq_true h2
    have h1 := (Nat.cast_le (α := ℝ)).mpr h1
    have h2 := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at h1 h2
    have a : (f40 (G.V.R (cd T v)) (cod (wd T v u)) : ℝ) ≤ Fw T (pc T c0 R g (pw W)) (fun v => (al v : ℝ)) (wF T G) (wO T G) v := hal v u k
    have a := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) C.lam)
    rw [q] at h1 h2
    simp only [val]
    constructor <;> linarith
  have pos (v) : 0 ≤ val v := by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := reg v; omega)
    exact le_trans (by positivity) (key v u (mem_nbr.mp hu)).1
  have sm : ∑ v, val v < C.Z * (m + 1) := by
    have f : C.lam * (3 * G.K * B1) + tot (fw C.N) n0 n1 n2 n3 < C.Z * (m + 1) + tot (fw C.P) n0 n1 n2 n3 := Nat.le_of_ble_eq_true fin
    have f := (Nat.cast_lt (α := ℝ)).mpr f
    push_cast at f
    rw [← tot_sum reg n, ← tot_sum reg n] at f
    have s := sum_Fw_le r Cp (I := fun v => (al v : ℝ)) (gf := wF T G) (go := wO T G) (K := (G.K : ℝ)) (u := wU T G) (w := wW T C) (wO_symm reg O.ok) (fun x y z _ => wU_zero reg O.ok x y z) (fun x y z _ => wW_zero reg sy x y z)
      (fun x y k => hco x y k)
    have s := s.trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) G.K))
    have s := mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) C.lam)
    simp only [val]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    linarith
  have Z0 : C.Z ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, zero_mul] at sm
    exact absurd (sum_nonneg fun v _ => pos v) (not_le.mpr sm)
  have Zp : (0 : ℝ) < C.Z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero Z0)
  refine ⟨Z0, fun v => ⌊val v / C.Z⌋₊, ?_, fun v u k => ?_⟩
  · have : ((∑ v, ⌊val v / C.Z⌋₊ : ℕ) : ℝ) < (m : ℝ) + 1 := by
      push_cast
      calc ∑ v, (⌊val v / C.Z⌋₊ : ℝ) ≤ ∑ v, val v / C.Z := sum_le_sum fun v _ => Nat.floor_le (div_nonneg (pos v) Zp.le)
        _ = (∑ v, val v) / C.Z := by rw [sum_div]
        _ < m + 1 := by rw [div_lt_iff₀ Zp]; linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · obtain ⟨h1, h2⟩ := key v u k
    exact ⟨Nat.le_floor (by rw [le_div_iff₀ Zp]; linarith), Nat.le_floor (by rw [le_div_iff₀ Zp]; linarith)⟩

/-! ### Words that do not occur, the cost is not negative -/
theorem Fw_one (r : T.Regular) (c : Cost T p) (a : ℝ) (v : Fin nv) : Fw T p (fun _ => a) (fun _ _ => a) (fun _ _ _ => a) v = a * Rs T p v := by
  have s1 : ∑ x ∈ T.nbr v, p x (T.turn x v) = ∑ x ∈ T.nbr v, p (T.turn v x) x := by
    rw [← nbr_next r v fun x => p x (T.turn x v)]
    exact sum_congr rfl fun x hx => by rw [(r.corner (mem_nbr.mp hx)).c.next]
  have s2 := st_rev r c.rot v
  have s3 : ∑ x ∈ T.nbr v, p v x = st T p v := rfl
  unfold Fw Rs
  rw [sum_sub_distrib, ← s1]
  have : ∀ x ∈ T.nbr v, a * p (T.turn v x) x + a * (st T p x - p v x - p x v - p (T.turn v x) x - p x (T.turn x v)) = a * (st T p x - p v x - p x v - p x (T.turn x v)) := fun x _ => by ring
  rw [sum_congr rfl this, ← mul_sum]
  simp only [sum_sub_distrib]
  rw [s2, s3]; ring

/-- the word of the row does not occur if the sum of the costs of all faces is at most `B` -/
def ImpR (c0 : ℝ) (nv : ℕ) (W : Wp) (B : ℕ) (r : Wo) : Prop := 256 * B < r.s ∧ ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g W.q 0 (mark T) → Cost T (pc T c0 R g (pw W)) →
  ∀ v u, T.edge v u → Word T v u r.w → (r.s : ℝ) / 256 ≤ Rs T (pc T c0 R g (pw W)) v
theorem impR_ok {m : ℕ} {l d' : List ℕ} {L : List BoxK.Bb} (Bx : BoxK.Good c0 m l d' L) {B : ℕ} {r : Wo} {t : BoxK.Tr BoxK.Lr} (k : WgtK.impOK B r = true) (h : WgtK.ringOK W L r.w r.be r.ga r.al r.s t = true) :
    ImpR c0 nv W B r := by
  unfold WgtK.impOK at k
  simp only [and2_iff, all_iff] at k
  obtain ⟨k0, k1, k2⟩ := k
  have k1 : r.al = 256 := Nat.eq_of_beq_eq_true k1
  rw [len_eq] at k2
  refine ⟨Nat.le_of_ble_eq_true k0, fun T Y R g H C v u e hw => ?_⟩
  have a := ring_wgt Bx H h e hw
  rw [Wr_eq (I := fun _ => (256 : ℝ)) (gf := fun _ _ => (256 : ℝ)) (go := fun _ _ _ => (256 : ℝ)) H.r C e hw (by rw [k1]; norm_num) (fun i hi => by rw [Nat.eq_of_beq_eq_true (k2 i hi).1]; norm_num)
    (fun i hi => by rw [Nat.eq_of_beq_eq_true (k2 i hi).2]; norm_num), Fw_one H.r C] at a
  linarith

theorem pos_wgt {m : ℕ} {l d' : List ℕ} {L : List BoxK.Bb} (Bx : BoxK.Good c0 m l d' L) (k : WgtK.posOK W L = true) (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ)
    (H : Hyp T c0 Y R g W.q 0 (mark T)) : Cost T (pc T c0 R g (pw W)) where
  rot x u h := by
    unfold pc cost
    rw [(H.r.corner h).b.next]; ring
  pos x u e := by
    have t := H.r.corner e
    unfold WgtK.posOK at k
    simp only [and2_iff, fast_force] at k
    obtain ⟨k1, k2, k3⟩ := k
    have b : W.b ≤ 1099511627776 := Nat.le_of_ble_eq_true k1
    have q : W.q < 65536 := Nat.le_of_ble_eq_true k2
    have f := x0_ok (P := pw W) Bx (by norm_num) (by norm_num) (by norm_num) k3
    have e1 : (((Nat.sub 1099511627776 W.b : ℕ) : ℤ) - 1099511627776) = -(W.b : ℤ) := by
      have : Nat.sub 1099511627776 W.b + W.b = 1099511627776 := Nat.sub_add_cancel b
      omega
    have e2 : ((-((Nat.mul 2 W.S : ℕ) : ℤ)), ed (Nat.mul 65536 W.q)) = sd (0 - 2 * (W.S : ℤ)) (0, (W.q : ℤ), 0) := by
      rw [show ed (Nat.mul 65536 W.q) = (0, (W.q : ℤ), 0) from ed_bdw q, show ((Nat.mul 2 W.S : ℕ) : ℤ) = 2 * W.S by show ((2 * W.S : ℕ) : ℤ) = _; push_cast; ring, zero_sub]; rfl
    rw [e1, e2] at f
    have i0 {x u : Fin nv} (h : T.edge x u) : CertK.InF 12582912 (xx c0 R g x u) := ⟨by have := H.x0 h; norm_num; linarith, .inl (by norm_num)⟩
    have := H.face_box (S := W.S) (b := W.b) (an := 0) t f (i0 t.xu) (i0 t.uy) (i0 t.yx)
    unfold LF at this
    have a := H.rho_free t.xu
    have b := H.rho_free t.uy
    have c := H.rho_free t.yx
    simp only [Int.cast_zero, zero_mul, sub_zero] at this
    push_cast at this
    have g : cost T c0 R g W.S W.q W.b 0 0 (mark T) x u = pc T c0 R g (pw W) x u := rfl
    rw [← g]; linarith

/-- all impossible words of the table `V0` have a row -/
def ImpT (c0 : ℝ) (nv : ℕ) (W : Wp) (V0 : Vl) (B : ℕ) : Prop := ∀ d < 4, ∃ l : List (List Wo), covD (V0.R d) (4 ^ (d + 4 - 1)) (d + 4) (l.map fun l => l.map WgtK.toRw) = true ∧ ∀ l' ∈ l, ∀ r ∈ l', ImpR c0 nv W B r

/-- the hypotheses of the class check for a hull -/
theorem Geo.wok (h : Geo c0 T) (c1 : c0 < 1) {n0 n1 n2 n3 B : ℕ} (Q : ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g W.q 0 (mark T) → Cost T (pc T c0 R g (pw W)))
    (M : ImpT c0 nv W V0 B) (big : 9 < nv) (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) (b1 : bud (pw W) nv n0 n1 B = true) :
    ∃ (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g W.q 0 (mark T) ∧ Mixed T ∧ Cost T (pc T c0 R g (pw W)) ∧ Cost (Wide.flip T) (pc (Wide.flip T) c0 (fun x u => R u x) (fun x u => g u x) (pw W)) ∧
      (∀ v u, T.edge v u → f40 (V0.R (cd T v)) (cod (wd T v u)) ≤ 0) ∧ ds T (pc T c0 R g (pw W)) ≤ 3 * B := by
  obtain ⟨Y, R, g, H, I⟩ := h.data c1
  have HW : Hyp T c0 Y R g W.q 0 (mark T) := H (pw W)
  have C := Q T Y R g HW
  have b := bud_ok (H (pw W)) I.degsum reg n b1
  refine ⟨Y, R, g, HW, mixed_of r reg I.linked big, C, Q _ Y _ _ HW.flip, fun v u e => ?_, b⟩
  have hD : cd T v + 4 = (T.nbr v).card := by have := reg v; unfold cd; omega
  obtain ⟨l, h1, h2⟩ := M _ (cd_lt reg v)
  have z4 : ∀ a ∈ wd T v u, a < 4 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact cd_lt reg _
  have key : ∀ l' ∈ l.map (fun l => l.map WgtK.toRw), ∀ r ∈ l', ∀ z, Turn z r.w → z ≠ wd T v u := by
    rintro l' hl r1 hr z tz rfl
    obtain ⟨l0, h0, rfl⟩ := List.mem_map.mp hl
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a1, a2⟩ := h2 l0 h0 r0 hr0
    obtain ⟨k, tz⟩ := tz
    have a3 := ring_turn (P := pw W) HW (fun v => (reg v).1) C (fun T' R' g' H' v' u' e' w' => a2 T' Y R' g' H' (Q T' Y R' g' H') v' u' e' w') e tz
    have a4 := Rs_le r C h.clique v
    have a1 := (Nat.cast_lt (α := ℝ)).mpr a1
    push_cast at a1
    linarith
  rcases covD_ok (Q := fun z _ => z ≠ wd T v u) (by omega) key h1 (by rw [wd_len, hD]) z4 with a | ⟨_, -, a⟩
  · exact Nat.le_of_eq a
  · exact absurd rfl a

/-- **The prices of the weighted stars of a class.** -/
theorem wslack (c1 : c0 < 1) {n0 n1 n2 n3 B : ℕ} (O : WOk c0 nv W G V0 0)
    (Q : ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g W.q 0 (mark T) → Cost T (pc T c0 R g (pw W))) (M : ImpT c0 nv W V0 B) (big : 9 < nv) {X : Wide.Cls} {C : Wc}
    (b1 : bud (pw W) nv n0 n1 B = true) (sy : C.sym = true) (fin : C.fin G.K B X.B n0 n1 n2 n3 = true) (h : WgtK.wcls G V0 0 C (Wide.ent0 X.t) n0 n1 n2 n3 = true) :
    Wide.StarsP (Geo (nv := nv) c0) X [n0, n1, n2, n3] := by
  intro T r reg n G'
  obtain ⟨Y, R, g, H, mx, Cp, C', b, hB⟩ := G'.wok c1 Q M big r reg n b1
  obtain ⟨-, s, h1, h2⟩ := wcls_ok O H reg mx n Cp C' b hB sy fin h
  refine ⟨s, h1, fun v u e => ?_⟩
  have e' : T.edge v (T.turn v u) := r.rev (r.corner e).yx
  obtain ⟨a, b⟩ := h2 v _ e'
  rw [Wide.ent0_eq _ (reg v).1 (reg v).2] at a b
  rw [num5r_eq, ← word_wd r reg e] at b
  have a' : num5 (wd T v (T.turn v u)) 0 = Wide.wnum (T.word v u).reverse := by rw [word_wd r reg e, List.reverse_reverse, num5_eq]; rfl
  rw [a'] at a
  exact ⟨b, a⟩

/-- **An excluded class** -/
theorem wnone (c1 : c0 < 1) {n0 n1 n2 n3 B : ℕ} (O : WOk c0 nv W G V0 0)
    (Q : ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g W.q 0 (mark T) → Cost T (pc T c0 R g (pw W))) (M : ImpT c0 nv W V0 B) (big : 9 < nv) {C : Wc} (z : C.Z = 0)
    (b1 : bud (pw W) nv n0 n1 B = true) (sy : C.sym = true) (fin : C.fin G.K B 0 n0 n1 n2 n3 = true) (h : WgtK.wcls G V0 0 C (fun _ _ => 0) n0 n1 n2 n3 = true)
    {T : Atlas nv} (r : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Wide.Counts T [n0, n1, n2, n3]) (G' : Geo c0 T) : False := by
  obtain ⟨Y, R, g, H, mx, Cp, C', b, hB⟩ := G'.wok c1 Q M big r reg n b1
  exact (wcls_ok O H reg mx n Cp C' b hB sy fin h).1 z

/-! ### The modules of a case -/
theorem rows_of {m : ℕ} {l d' : List ℕ} {L : List BoxK.Bb} (Bx : BoxK.Good c0 m l d' L) {d : ℕ} {l : List Wo} (k : allL (WgtK.woOK G d) l = true) (h : ∀ r ∈ l, ∃ t, WgtK.ringOK W L r.w r.be r.ga r.al r.s t = true) :
    ∀ r ∈ l, WgtK.woOK G d r = true ∧ RowW c0 nv W G r := fun r hr => by
  have a := allL_iff.mp k r hr
  obtain ⟨t, b⟩ := h r hr
  exact ⟨a, row_ok Bx a b⟩
theorem imps_of {m : ℕ} {l d' : List ℕ} {L : List BoxK.Bb} (Bx : BoxK.Good c0 m l d' L) {B : ℕ} {l : List Wo} (k : allL (WgtK.impOK B) l = true) (h : ∀ r ∈ l, ∃ t, WgtK.ringOK W L r.w r.be r.ga r.al r.s t = true) :
    ∀ r ∈ l, ImpR c0 nv W B r := fun r hr => by
  obtain ⟨t, b⟩ := h r hr
  exact impR_ok Bx (allL_iff.mp k r hr) b
/-- a statement for the four degrees -/
theorem four {Q : ℕ → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) : ∀ d < 4, Q d := fun d hd => by
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  exacts [h0, h1, h2, h3]

end Tammes.Star
