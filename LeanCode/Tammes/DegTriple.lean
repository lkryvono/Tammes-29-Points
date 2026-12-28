import Tammes.DegRim

/-! # Three exceptional vertices (worker B; certificates of worker X4, cert/work/x4/n29/README.md)

The vertices `c 0, c 1, c 2` have the degrees `d`, all other vertices have degrees between `lo` and `hi`. The centres `i` and `j` are neighbours if `i ≠ j` and `i + j ≤ e`: with
`e = 0, 1, 2, 3` this is every graph on three vertices, up to the order. Labels: 0, 1, 2 for the centres, `3 + 2 m` for another vertex of degree at most 5 and `4 + 2 m` for one of degree
at least 6, where the bits of `m` say which centres it touches. The rest is as in `Tammes/DegTwo.lean`: weights and corner prices depend on the labels, the price `r i` is added at a
corner in a tile that contains the centre `i`, and a transfer passes through the edges opposite the centre `i` if the bit `i` of `rim` is set.
- `three_centres`: the numbers exclude such a triple.
- `one_three`: at most one vertex of degree 3, from two certificates with the degrees `(k, 3, 3)`.
- `no_three`: not three vertices of degree `k`, from the four graphs. -/

noncomputable section
namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

structure ThreeData where
  (d : List ℕ) (e rim lo hi : ℕ) (w p : List ℤ) (r : List (List ℤ)) (es : List LinkEdge) (L : ℤ) (v : List ℤ) (m : ℤ)

namespace ThreeData
def su (f : ℕ → ℤ) : ℤ := f 0 + (f 1 + f 2)
theorem su_eq (f : ℕ → ℤ) : su f = ∑ i ∈ range 3, f i := by simp only [sum_range_succ, range_zero, sum_empty, su]; ring
variable (D : ThreeData)
def K (i : ℕ) : ℕ := D.d.getD i 0
/-- the centres `i` and `j` are neighbours -/
def nr (i j : ℕ) : Bool := decide (i ≠ j ∧ i + j ≤ D.e)
/-- the vertices with the label `a` are neighbours of the centre `i` -/
def nc (i a : ℕ) : Bool := if a < 3 then D.nr i a else decide ((a - 3) / 2 / 2 ^ i % 2 = 1)
def al (i : ℕ) : Bool := decide (D.rim / 2 ^ i % 2 = 1)
def W (a : ℕ) : ℤ := D.w.getD a 0
def P (a : ℕ) : ℤ := D.p.getD a 0
def rr (i a : ℕ) : ℤ := (D.r.getD i []).getD a 0
def ed (a b : ℕ) : LinkEdge := LinkData.look D.es a b
def sg (i a b c : ℕ) : ℤ := if D.al i then if c = i then 1 else if D.nc i a && D.nc i b then -1 else 0 else 0
def sd (a b c : ℕ) : ℤ × ℤ × ℤ × ℤ := (D.W a + D.W b, (D.ed a b).n, (D.ed a b).q, su fun i => D.sg i a b c * (D.ed a b).b.getD i 0)
def cs (a b c : ℕ) : ℤ := su fun i => D.sg i a b c * (D.ed a b).B.getD i 0
def ex (i a b c : ℕ) : ℤ := (if b = i then D.rr i a else 0) + if c = i then D.rr i a else 0
def pr (a b c : ℕ) : ℤ := D.P a + su fun i => D.ex i a b c
def tot (a b c : ℕ) : ℤ := D.pr a b c + D.pr b c a + D.pr c a b - (D.cs a b c + D.cs b c a + D.cs c a b)
def row (a b c : ℕ) : Row := (D.sd a b c, D.sd b c a, D.sd c a b, D.tot a b c)
/-- the other corners of a tile with a centre are its neighbours -/
def ad0 (a b c : ℕ) : Bool := !decide (a < 3) || (D.nc a b && D.nc a c)
/-- not three neighbours of the centre `i` -/
def no3 (i a b c : ℕ) : Bool := !(D.al i && (D.nc i a && D.nc i b && D.nc i c))
def ad (a b c : ℕ) : Bool := (D.ad0 a b c && D.ad0 b c a && D.ad0 c a b) && (D.no3 0 a b c && D.no3 1 a b c && D.no3 2 a b c)
def trips : List (ℕ × ℕ × ℕ) := (List.range 19).flatMap fun a => (List.range 19).flatMap fun b => (List.range 19).filterMap fun c =>
  if a ≤ b ∧ b ≤ c ∧ D.ad a b c = true then some (a, b, c) else none
def rows : List Row := D.trips.map fun t => D.row t.1 t.2.1 t.2.2
/-- a vertex with the label `l` and the degree `d`, times `10 ^ 6` -/
def st (l d : ℕ) : ℤ := D.W l * piHi + (-(d * D.P l) + D.L * (6 - d) + su fun i => if D.nc i l then D.v.getD i 0 - 2 * D.rr i l else 0) * 10 ^ 6
def Num (N : ℕ) : Prop := (∀ l < 19, D.W l ≤ 0) ∧
  (∀ m < 8, ∀ d ≤ D.hi, D.lo ≤ d → (d < 6 → D.m * 10 ^ 6 ≤ D.st (3 + 2 * m) d) ∧ (6 ≤ d → D.m * 10 ^ 6 ≤ D.st (4 + 2 * m) d)) ∧
    (12 * D.L + su fun i => D.K i * D.v.getD i 0) * 10 ^ 6 < (su fun i => D.st i (D.K i)) + (N - 3) * D.m * 10 ^ 6
instance (N : ℕ) : Decidable (D.Num N) := by unfold Num; infer_instance

variable {D}
theorem look_comm (a b : ℕ) : (D.ed a b).n = (D.ed b a).n ∧ (D.ed a b).q = (D.ed b a).q ∧ (D.ed a b).b = (D.ed b a).b ∧ (D.ed a b).B = (D.ed b a).B := LinkData.look_comm D.es a b
theorem sg_comm (i a b c : ℕ) : D.sg i a b c = D.sg i b a c := by unfold sg; rw [Bool.and_comm (D.nc i a)]
theorem sd_comm (a b c : ℕ) : D.sd a b c = D.sd b a c := by
  obtain ⟨h1, h2, h3, -⟩ := look_comm (D := D) a b
  unfold sd; simp only [h1, h2, h3, sg_comm _ a b c, add_comm (D.W a)]
theorem cs_comm (a b c : ℕ) : D.cs a b c = D.cs b a c := by
  obtain ⟨-, -, -, h4⟩ := look_comm (D := D) a b
  unfold cs; simp only [h4, sg_comm _ a b c]
theorem pr_comm (a b c : ℕ) : D.pr a b c = D.pr a c b := by unfold pr ex; simp only [add_comm (if b = _ then _ else (0 : ℤ))]
theorem tot_swap (a b c : ℕ) : D.tot c b a = D.tot a b c := by
  unfold tot; rw [cs_comm c b a, cs_comm b a c, cs_comm a c b, pr_comm c b a, pr_comm b a c, pr_comm a c b]; ring
theorem tot_rot (a b c : ℕ) : D.tot b c a = D.tot a b c := by unfold tot; ring
theorem ad0_comm (a b c : ℕ) : D.ad0 a b c = D.ad0 a c b := by unfold ad0; rw [Bool.and_comm (D.nc a b)]
theorem no3_rot (i a b c : ℕ) : D.no3 i b c a = D.no3 i a b c := by unfold no3; cases D.nc i a <;> cases D.nc i b <;> cases D.nc i c <;> rfl
theorem no3_swap (i a b c : ℕ) : D.no3 i c b a = D.no3 i a b c := by unfold no3; cases D.nc i a <;> cases D.nc i b <;> cases D.nc i c <;> rfl
theorem ad_iff {a b c : ℕ} : D.ad a b c = true ↔ ((D.ad0 a b c = true ∧ D.ad0 b c a = true ∧ D.ad0 c a b = true) ∧ D.no3 0 a b c = true ∧ D.no3 1 a b c = true ∧ D.no3 2 a b c = true) := by
  unfold ad; simp only [Bool.and_eq_true, and_assoc]
theorem ad_rot {a b c : ℕ} (h : D.ad a b c = true) : D.ad b c a = true := by
  rw [ad_iff] at h ⊢
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h
  exact ⟨⟨a2, a3, a1⟩, by simp only [no3_rot]; exact a4⟩
theorem ad_swap {a b c : ℕ} (h : D.ad a b c = true) : D.ad c b a = true := by
  rw [ad_iff] at h ⊢
  obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h
  exact ⟨⟨by rw [ad0_comm]; exact a3, by rw [ad0_comm]; exact a2, by rw [ad0_comm]; exact a1⟩, by simp only [no3_swap]; exact a4⟩

/-- the bound of a tile with these labels -/
def Ok (D : ThreeData) (c0 : ℝ) (a b c : ℕ) : Prop := TileBound c0 (D.sd a b c) (D.sd b c a) (D.sd c a b) (D.tot a b c)
theorem Ok.rot {a b c : ℕ} (h : D.Ok c0 a b c) : D.Ok c0 b c a := by unfold Ok; rw [tot_rot]; exact TileBound.rot' h
theorem Ok.swap {a b c : ℕ} (h : D.Ok c0 a b c) : D.Ok c0 c b a := by
  unfold Ok; rw [tot_swap, sd_comm c b a, sd_comm b a c, sd_comm a c b]; exact TileBound.rot' (TileBound.swap' h)

theorem Ok.all (h : ∀ r ∈ D.rows, Holds c0 r) {a b c : ℕ} (ha : a < 19) (hb : b < 19) (hc : c < 19) (k : D.ad a b c = true) : D.Ok c0 a b c := by
  have s : ∀ a b c, a < 19 → b < 19 → c < 19 → a ≤ b → b ≤ c → D.ad a b c = true → D.Ok c0 a b c := by
    intro a b c ha hb hc ab bc k
    have q : (a, b, c) ∈ D.trips := by
      unfold trips
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
      exact ⟨a, ha, b, hb, c, hc, by rw [if_pos ⟨ab, bc, k⟩]⟩
    have q' : D.row a b c ∈ D.rows := List.mem_map_of_mem (f := fun t : ℕ × ℕ × ℕ => D.row t.1 t.2.1 t.2.2) q
    have := h (D.row a b c) q'
    unfold Holds row at this
    unfold Ok; exact this
  rcases le_total a b with a1 | a1 <;> rcases le_total b c with a2 | a2 <;> rcases le_total a c with a3 | a3
  · exact s a b c ha hb hc a1 a2 k
  · exact s a b c ha hb hc a1 a2 k
  · exact (s a c b ha hc hb a3 a2 (ad_swap (ad_rot k))).rot.swap
  · exact (s c a b hc ha hb a3 a1 (ad_rot (ad_rot k))).rot
  · exact (s b a c hb ha hc a1 a3 (ad_swap (ad_rot (ad_rot k)))).rot.rot.swap
  · exact (s b c a hb hc ha a2 a3 (ad_rot k)).rot.rot
  · exact (s c b a hc hb ha a2 a1 (ad_swap k)).swap
  · exact (s c b a hc hb ha a2 a1 (ad_swap k)).swap

/-- the three centres with the edges between them -/
structure Cen (D : ThreeData) (T : Atlas N) (c : ℕ → Fin N) : Prop where
  inj : ∀ i < 3, ∀ j < 3, c i = c j → i = j
  adj : ∀ i < 3, ∀ j < 3, T.edge (c i) (c j) ↔ D.nr i j = true

/-- outside the three centres -/
def Out (c : ℕ → Fin N) (v : Fin N) : Prop := ∀ i < 3, v ≠ c i

open Classical in
/-- the label of a vertex -/
def lb (T : Atlas N) (c : ℕ → Fin N) (v : Fin N) : ℕ :=
  if v = c 0 then 0 else if v = c 1 then 1 else if v = c 2 then 2 else
    (if (T.nbr v).card < 6 then 3 else 4) + 2 * ((if T.edge (c 0) v then 1 else 0) + 2 * (if T.edge (c 1) v then 1 else 0) + 4 * if T.edge (c 2) v then 1 else 0)

variable {c : ℕ → Fin N}
theorem lb_lt (v : Fin N) : lb T c v < 19 := by
  unfold lb; split_ifs <;> decide
theorem lb_c (K : Cen D T c) {i : ℕ} (hi : i < 3) : lb T c (c i) = i := by
  have h (i j : ℕ) (hi : i < 3) (hj : j < 3) (ne : i ≠ j) : c i ≠ c j := fun e => ne (K.inj i hi j hj e)
  unfold lb
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · simp
  · simp [h 1 0]
  · simp [h 2 0, h 2 1]
theorem lb_out {v : Fin N} (h : Out c v) : lb T c v = (if (T.nbr v).card < 6 then 3 else 4) +
    2 * ((open Classical in if T.edge (c 0) v then 1 else 0) + 2 * (open Classical in if T.edge (c 1) v then 1 else 0) + 4 * open Classical in if T.edge (c 2) v then 1 else 0) := by
  unfold lb; rw [if_neg (h 0 (by omega)), if_neg (h 1 (by omega)), if_neg (h 2 (by omega))]
theorem lb_out3 {v : Fin N} (h : Out c v) : 3 ≤ lb T c v := by rw [lb_out h]; split_ifs <;> omega
theorem lb_i (K : Cen D T c) {i : ℕ} (hi : i < 3) {v : Fin N} : lb T c v = i ↔ v = c i := by
  refine ⟨fun h => ?_, fun h => by rw [h, lb_c K hi]⟩
  by_contra ne
  by_cases o : Out c v
  · have := lb_out3 (T := T) o; omega
  · unfold Out at o; push Not at o
    obtain ⟨j, hj, e⟩ := o
    rw [e, lb_c K hj] at h; subst h; exact ne e

theorem lb_nc (K : Cen D T c) {i : ℕ} (hi : i < 3) (v : Fin N) : D.nc i (lb T c v) = true ↔ T.edge (c i) v := by
  by_cases o : Out c v
  · have o3 := lb_out3 (T := T) o
    have a : ¬ lb T c v < 3 := by omega
    simp only [nc, if_neg a, decide_eq_true_eq]
    rw [lb_out o]
    by_cases d : (T.nbr v).card < 6 <;> by_cases e0 : T.edge (c 0) v <;> by_cases e1 : T.edge (c 1) v <;> by_cases e2 : T.edge (c 2) v <;>
      (obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega) <;> simp [d, e0, e1, e2]
  · unfold Out at o; push Not at o
    obtain ⟨j, hj, rfl⟩ := o
    rw [lb_c K hj, K.adj i hi j hj]
    simp only [nc, if_pos hj]

theorem ad_tile (r : T.Regular) (K : Cen D T c) (F : ∀ i < 3, D.al i = true → TwoData.Rim T (c i)) {x u y : Fin N} (t : T.Tri x u y) :
    D.ad (lb T c x) (lb T c u) (lb T c y) = true := by
  have a0 (x u y : Fin N) (t : T.Tri x u y) : D.ad0 (lb T c x) (lb T c u) (lb T c y) = true := by
    unfold ad0
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true]
    by_cases h : lb T c x < 3
    · right
      have e := (lb_i K h).mp rfl
      rw [lb_nc K h, lb_nc K h, ← e]; exact ⟨t.xu, r.rev t.yx⟩
    · exact Or.inl h
  have a1 (i : ℕ) (hi : i < 3) : D.no3 i (lb T c x) (lb T c u) (lb T c y) = true := by
    unfold no3
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, lb_nc K hi]
    rintro ⟨a, ⟨e1, e2⟩, e3⟩
    exact (F i hi a).2 x u y t ⟨e1, e2, e3⟩
  rw [ad_iff]
  exact ⟨⟨a0 x u y t, a0 u y x t.rot, a0 y x u t.rot.rot⟩, a1 0 (by omega), a1 1 (by omega), a1 2 (by omega)⟩

/-- **Three exceptional vertices do not occur**, if the rows hold and the numbers fit. -/
theorem three_centres (D : ThreeData) (h1 : c0 < 1) (h : ∀ r ∈ D.rows, Holds c0 r) (num : D.Num N) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (K : Cen D T c)
    (F : ∀ i < 3, D.al i = true → TwoData.Rim T (c i)) (dk : ∀ i < 3, (T.nbr (c i)).card = D.K i)
    (deg : ∀ v, Out c v → D.lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ D.hi) : False := by
  classical
  obtain ⟨w0, low, num⟩ := num
  have r := H.sphere.toRegular
  have M := H.toMetric
  let l : Fin N → ℕ := lb T c
  let o : ℕ → Fin N → Fin N → ℤ := fun i x u => if D.al i then opp T (c i) x u else 0
  have eo {i : ℕ} (hi : i < 3) {x u y : Fin N} (t : T.Tri x u y) : o i x u = D.sg i (l x) (l u) (l y) := by
    simp only [o, sg]
    by_cases a : D.al i = true
    · rw [if_pos a, if_pos a, TwoData.opp_eq r (F i hi a) t]
      simp only [lb_i K hi, Bool.and_eq_true, l, lb_nc K hi]
    · rw [if_neg a, if_neg a]
  have ar (i : ℕ) (x u : Fin N) : o i u x = -o i x u := by simp only [o, opp_rev (c i) x u]; split_ifs <;> simp
  let p : Fin N → Fin N → ℤ := fun x u => D.P (l x) + ∑ i ∈ range 3, ((if u = c i then D.rr i (l x) else 0) + if T.turn x u = c i then D.rr i (l x) else 0)
  have ep {x u y : Fin N} (t : T.Tri x u y) : p x u = D.pr (l x) (l u) (l y) := by
    simp only [p, pr, su_eq, ex, t.a.next]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    simp only [l, lb_i K hi]
  have lk' {x u : Fin N} := look_comm (D := D) (l x) (l u)
  have key := sum_corners r M s h1 (fun v => D.W (l v)) (fun x u => (D.ed (l x) (l u)).n) (fun x u => (D.ed (l x) (l u)).q)
    (fun x u => ∑ i ∈ range 3, o i x u * (D.ed (l x) (l u)).b.getD i 0) p (fun x u => ∑ i ∈ range 3, o i x u * (D.ed (l x) (l u)).B.getD i 0)
    (fun _ _ => Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _) (fun x u _ => by rw [show (D.ed (l x) (l u)).n = _ from lk'.1])
    (fun x u _ => by rw [show (D.ed (l x) (l u)).q = _ from lk'.2.1])
    (fun x u _ => by rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_; rw [ar i x u, show (D.ed (l x) (l u)).b = _ from lk'.2.2.1]; ring)
    (fun x u _ => by rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_; rw [ar i x u, show (D.ed (l x) (l u)).B = _ from lk'.2.2.2]; ring)
    (fun x u y t => by
      have q := Ok.all h (lb_lt x) (lb_lt u) (lb_lt y) (ad_tile r K F t)
      have eb {x u y : Fin N} (t : T.Tri x u y) (f : List ℤ) : ∑ i ∈ range 3, o i x u * f.getD i 0 = su fun i => D.sg i (l x) (l u) (l y) * f.getD i 0 := by
        rw [su_eq]; exact sum_congr rfl fun i hi => by rw [eo (mem_range.mp hi) t]
      unfold Ok at q
      rw [ep t, ep t.rot, ep t.rot.rot, eb t, eb t.rot, eb t.rot.rot, eb t, eb t.rot, eb t.rot.rot]
      exact q)
  have sp (x : Fin N) : ∑ u ∈ T.nbr x, p x u = (T.nbr x).card * D.P (l x) + ∑ i ∈ range 3, if D.nc i (l x) then 2 * D.rr i (l x) else 0 := by
    simp only [p, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [TwoData.sum_in r (c i) x]
    simp only [l, lb_nc K (mem_range.mp hi)]
  simp only [sp] at key
  have dg := H.darts
  let F' : Fin N → ℝ := fun v => 2 * Real.pi * (D.W (l v) : ℝ) - (((T.nbr v).card * D.P (l v) + ∑ i ∈ range 3, if D.nc i (l v) then 2 * D.rr i (l v) else 0 : ℤ) : ℝ) / 2 ^ 16
    + (D.L : ℝ) / 2 ^ 16 * (6 - (T.nbr v).card) + ((∑ i ∈ range 3, if D.nc i (l v) then D.v.getD i 0 else 0 : ℤ) : ℝ) / 2 ^ 16
  have stl (v : Fin N) {z : ℤ} (hz : z ≤ D.st (l v) (T.nbr v).card) : (z : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ F' v := by
    have a := two_pi_ge (w0 (l v) (lb_lt v))
    have h' : (z : ℝ) ≤ D.st (l v) (T.nbr v).card := by exact_mod_cast hz
    have b : (z : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ (D.st (l v) (T.nbr v).card : ℝ) / 10 ^ 6 / 2 ^ 16 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h' (by norm_num)) (by norm_num)
    refine b.trans (le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_left (sub_le_sub_right a _) _) _))
    have e : D.st (l v) (T.nbr v).card = D.W (l v) * piHi + (-((T.nbr v).card * D.P (l v)) + D.L * (6 - (T.nbr v).card) +
        ((∑ i ∈ range 3, if D.nc i (l v) then D.v.getD i 0 else 0) - ∑ i ∈ range 3, if D.nc i (l v) then 2 * D.rr i (l v) else 0)) * 10 ^ 6 := by
      unfold st; rw [su_eq, ← sum_sub_distrib]
      congr 4
      funext i; split_ifs <;> simp
    rw [e]; push_cast; ring
  let G : Fin N → ℝ := fun v => (D.m : ℝ) / 2 ^ 16 + ∑ i ∈ range 3, if v = c i then (D.st i (D.K i) : ℝ) / 10 ^ 6 / 2 ^ 16 - (D.m : ℝ) / 2 ^ 16 else 0
  have le : ∀ v, G v ≤ F' v := by
    intro v
    by_cases o : Out c v
    · have q := deg v o
      have fin : D.m * 10 ^ 6 ≤ D.st (l v) (T.nbr v).card := by
        let m : ℕ := (if T.edge (c 0) v then 1 else 0) + 2 * (if T.edge (c 1) v then 1 else 0) + 4 * if T.edge (c 2) v then 1 else 0
        have hm : m < 8 := by simp only [m]; split_ifs <;> omega
        have q' := low m hm _ q.2 q.1
        have e : l v = (if (T.nbr v).card < 6 then 3 else 4) + 2 * m := by simp only [l, lb_out o, m]
        by_cases h6 : (T.nbr v).card < 6
        · rw [e, if_pos h6]; exact q'.1 h6
        · rw [e, if_neg h6]; exact q'.2 (not_lt.mp h6)
      have := stl v fin
      have cst : ((D.m * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = (D.m : ℝ) / 2 ^ 16 := by push_cast; ring
      rw [cst] at this
      simp only [G]
      rw [sum_eq_zero fun i hi => if_neg (o i (mem_range.mp hi))]; linarith
    · unfold Out at o; push Not at o
      obtain ⟨j, hj, rfl⟩ := o
      have := stl (c j) (z := D.st j (D.K j)) (by rw [show l (c j) = j from lb_c K hj, dk j hj])
      simp only [G]
      rw [sum_eq_single_of_mem j (mem_range.mpr hj) fun i hi ne => if_neg fun e => ne (K.inj i (mem_range.mp hi) j hj e.symm), if_pos rfl]; linarith
  have q := sum_le_sum fun v (_ : v ∈ univ) => le v
  have b' : ∑ v, (D.L : ℝ) / 2 ^ 16 * (6 - ((T.nbr v).card : ℝ)) = 12 * ((D.L : ℝ) / 2 ^ 16) := by
    rw [← mul_sum, sum_sub_distrib, dg]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have b'' : ∑ v, ((∑ i ∈ range 3, if D.nc i (l v) then D.v.getD i 0 else 0 : ℤ) : ℝ) / 2 ^ 16 = ((su fun i => D.K i * D.v.getD i 0 : ℤ) : ℝ) / 2 ^ 16 := by
    rw [← sum_div, ← Int.cast_sum, sum_comm, su_eq]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [← dk i hi, ← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    ext v; simp only [mem_filter, mem_univ, true_and, l, lb_nc K hi, Atlas.mem_nbr]
  simp only [F', sum_add_distrib, sum_sub_distrib, b', b'', ← mul_sum, ← sum_div] at q
  have g1 : ∑ v, G v = N * ((D.m : ℝ) / 2 ^ 16) + ∑ i ∈ range 3, ((D.st i (D.K i) : ℝ) / 10 ^ 6 / 2 ^ 16 - (D.m : ℝ) / 2 ^ 16) := by
    simp only [G, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq' univ (c i)]; simp
  have g2 : ∑ i ∈ range 3, ((D.st i (D.K i) : ℝ) / 10 ^ 6 / 2 ^ 16 - (D.m : ℝ) / 2 ^ 16) = (D.st 0 (D.K 0) : ℝ) / 10 ^ 6 / 2 ^ 16 + (D.st 1 (D.K 1) : ℝ) / 10 ^ 6 / 2 ^ 16
      + (D.st 2 (D.K 2) : ℝ) / 10 ^ 6 / 2 ^ 16 - 3 * ((D.m : ℝ) / 2 ^ 16) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
  rw [g1, g2] at q
  have t : (((12 * D.L + su fun i => D.K i * D.v.getD i 0) * 10 ^ 6 : ℤ) : ℝ) < (((su fun i => D.st i (D.K i)) + (N - 3) * D.m * 10 ^ 6 : ℤ) : ℝ) := by exact_mod_cast num
  have t' := div_lt_div_of_pos_right (div_lt_div_of_pos_right t (by norm_num : (0 : ℝ) < 10 ^ 6)) (by norm_num : (0 : ℝ) < 2 ^ 16)
  have k1 : ∑ v, (D.W (l v) : ℝ) = ((∑ v, D.W (l v) : ℤ) : ℝ) := by push_cast; rfl
  have k2 : ∀ f : Fin N → ℤ, ∑ v, ((f v : ℤ) : ℝ) = ((∑ v, f v : ℤ) : ℝ) := fun f => by push_cast; rfl
  rw [k1, k2 fun v => _] at q
  have key' := div_le_div_of_nonneg_right key (by norm_num : (0 : ℝ) ≤ 2 ^ 16)
  have u1 : 2 * Real.pi * 2 ^ 16 * ((∑ v, D.W (l v) : ℤ) : ℝ) / 2 ^ 16 = 2 * Real.pi * ((∑ v, D.W (l v) : ℤ) : ℝ) := by ring
  rw [u1] at key'
  have u2 : (((12 * D.L + su fun i => D.K i * D.v.getD i 0) * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = 12 * ((D.L : ℝ) / 2 ^ 16) + ((su fun i => D.K i * D.v.getD i 0 : ℤ) : ℝ) / 2 ^ 16 := by
    push_cast; ring
  have u3 : (((su fun i => D.st i (D.K i)) + (N - 3) * D.m * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = (D.st 0 (D.K 0) : ℝ) / 10 ^ 6 / 2 ^ 16 + (D.st 1 (D.K 1) : ℝ) / 10 ^ 6 / 2 ^ 16
      + (D.st 2 (D.K 2) : ℝ) / 10 ^ 6 / 2 ^ 16 + (N - 3) * ((D.m : ℝ) / 2 ^ 16) := by unfold su; push_cast; ring
  rw [u2, u3] at t'
  linarith

/-- three vertices as a function of the number of the centre -/
def tri (A B C : Fin N) : ℕ → Fin N := fun i => if i = 0 then A else if i = 1 then B else C

/-- `three_centres` with names for the three vertices -/
theorem three (D : ThreeData) (h1 : c0 < 1) (h : ∀ r ∈ D.rows, Holds c0 r) (num : D.Num N) (H : IsHull T c0 Y R g) (s : Sep c0 Y) {A B C : Fin N} (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (eab : T.edge A B ↔ 1 ≤ D.e) (eac : T.edge A C ↔ 2 ≤ D.e) (ebc : T.edge B C ↔ 3 ≤ D.e) (ra : D.al 0 = true → TwoData.Rim T A) (rb : D.al 1 = true → TwoData.Rim T B)
    (rc : D.al 2 = true → TwoData.Rim T C) (da : (T.nbr A).card = D.K 0) (db : (T.nbr B).card = D.K 1) (dc : (T.nbr C).card = D.K 2)
    (deg : ∀ v, v ≠ A → v ≠ B → v ≠ C → D.lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ D.hi) : False := by
  have r := H.reg
  have sym {x y : Fin N} : T.edge x y ↔ T.edge y x := ⟨r.rev, r.rev⟩
  have lp (x : Fin N) : ¬ T.edge x x := fun e => r.ne e rfl
  refine three_centres D h1 h num H s (c := tri A B C) ⟨fun i hi j hj e => ?_, fun i hi j hj => ?_⟩ (fun i hi => ?_) (fun i hi => ?_) fun v o => deg v (o 0 (by omega)) (o 1 (by omega)) (o 2 (by omega))
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals simp [tri, ab, ac, bc, ab.symm, ac.symm, bc.symm] at e ⊢
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals simp [tri, nr, lp, eab, eac, ebc, sym (x := B) (y := A), sym (x := C) (y := A), sym (x := C) (y := B)]
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [ra, rb, rc]
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [da, db, dc]

/-- the same certificate with the degree `k` of the first centre: the tiles do not change -/
def hub (D : ThreeData) (k : ℕ) : ThreeData := { D with d := [k, 3, 3] }
theorem hub_rows (D : ThreeData) (k : ℕ) : (D.hub k).rows = D.rows := rfl

/-- **At most one vertex of degree 3**, from two certificates for the degrees `(k, 3, 3)` whose numbers fit for every `k`: the first centre is a neighbour of the first vertex of degree 3; it
does not touch the second one (`D`), or it does (`E`). -/
theorem one_three (D E : ThreeData) (h1 : c0 < 1) (hN : 5 ≤ N) {hi : ℕ} (rD : ∀ r ∈ D.rows, Holds c0 r) (rE : ∀ r ∈ E.rows, Holds c0 r)
    (num : ∀ k ≤ hi, 4 ≤ k → (D.hub k).Num N ∧ (E.hub k).Num N) (fD : D.e = 1 ∧ D.lo = 3 ∧ D.hi = hi ∧ D.al 0 = false) (fE : E.e = 2 ∧ E.lo = 3 ∧ E.hi = hi ∧ E.al 0 = false)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (le : ∀ v, (T.nbr v).card ≤ hi) (a b : Fin N) (ha : (T.nbr a).card = 3) (hb : (T.nbr b).card = 3) : a = b := by
  classical
  by_contra ne
  have r := H.reg
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (T.nbr a).card by omega)
  have e : T.edge a v := Atlas.mem_nbr.mp hv
  have v3 : (T.nbr v).card ≠ 3 := fun h => LinkData.not_adj H hN ha h e
  have v4 : 4 ≤ (T.nbr v).card := by have := r.degree v; omega
  have nab : ¬ T.edge a b := fun h => LinkData.not_adj H hN ha hb h
  have vb : v ≠ b := fun h => by rw [h] at v3; exact v3 hb
  have go : ∀ (D : ThreeData) (q : ℕ), (∀ r ∈ D.rows, Holds c0 r) → (D.hub (T.nbr v).card).Num N → D.e = q ∧ D.lo = 3 ∧ D.hi = hi ∧ D.al 0 = false → 1 ≤ q → q ≤ 2 →
      (T.edge v b ↔ 2 ≤ q) → False := fun D q rows num ⟨he, lo, hh, a0⟩ q1 q2 hq => by
    have he' : (D.hub (T.nbr v).card).e = q := he
    exact three (D.hub (T.nbr v).card) h1 (by rw [hub_rows]; exact rows) num H s (r.ne e).symm vb ne (by rw [he']; exact ⟨fun _ => q1, fun _ => r.rev e⟩) (by rw [he']; exact hq)
      (by rw [he']; exact ⟨fun h => (nab h).elim, fun h => by omega⟩) (fun h => absurd (h.symm.trans a0) (by decide)) (fun _ => TwoData.rim_of_three H hN ha)
      (fun _ => TwoData.rim_of_three H hN hb) rfl ha hb fun w _ _ _ => ⟨lo.le.trans (r.degree w), (le w).trans hh.ge⟩
  by_cases f : T.edge v b
  · exact go E 2 rE (num _ (le v) v4).2 fE (by omega) le_rfl ⟨fun _ => le_rfl, fun _ => f⟩
  · exact go D 1 rD (num _ (le v) v4).1 fD le_rfl (by omega) ⟨fun h => (f h).elim, fun h => by omega⟩

/-- **Not three vertices of degree `k`**, from the certificates for the four graphs on three vertices -/
theorem no_three (h1 : c0 < 1) (L : List ThreeData) {hi k : ℕ} (rows : ∀ D ∈ L, ∀ r ∈ D.rows, Holds c0 r) (num : ∀ D ∈ L, D.Num N)
    (form : ∀ D ∈ L, D.K 0 = k ∧ D.K 1 = k ∧ D.K 2 = k ∧ D.lo = 4 ∧ D.hi = hi) (cov : ∀ e ≤ 3, ∃ D ∈ L, D.e = e)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (rim : ∀ v, TwoData.Rim T v) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) {a b c : Fin N} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : (T.nbr a).card = k) (hb : (T.nbr b).card = k) (hc : (T.nbr c).card = k) : False := by
  have r := H.reg
  have go : ∀ q ≤ 3, ∀ {a b c : Fin N}, a ≠ b → a ≠ c → b ≠ c → (T.nbr a).card = k → (T.nbr b).card = k → (T.nbr c).card = k →
      (T.edge a b ↔ 1 ≤ q) → (T.edge a c ↔ 2 ≤ q) → (T.edge b c ↔ 3 ≤ q) → False := fun q q3 a b c ab ac bc ha hb hc e1 e2 e3 => by
    obtain ⟨D, hD, he⟩ := cov q q3
    obtain ⟨k0, k1, k2, lo, hh⟩ := form D hD
    exact three D h1 (rows D hD) (num D hD) H s ab ac bc (by rw [he]; exact e1) (by rw [he]; exact e2) (by rw [he]; exact e3) (fun _ => rim a) (fun _ => rim b) (fun _ => rim c)
      (ha.trans k0.symm) (hb.trans k1.symm) (hc.trans k2.symm) fun w _ _ _ => ⟨by rw [lo]; exact (deg w).1, (deg w).2.trans hh.ge⟩
  have sym {x y : Fin N} : T.edge x y ↔ T.edge y x := ⟨r.rev, r.rev⟩
  by_cases x : T.edge a b <;> by_cases y : T.edge a c <;> by_cases z : T.edge b c
  · exact go 3 le_rfl ab ac bc ha hb hc (by simp [x]) (by simp [y]) (by simp [z])
  · exact go 2 (by omega) ab ac bc ha hb hc (by simp [x]) (by simp [y]) (by simp [z])
  · exact go 2 (by omega) ab.symm bc ac hb ha hc (by simp [sym (x := b) (y := a), x]) (by simp [z]) (by simp [y])
  · exact go 1 (by omega) ab ac bc ha hb hc (by simp [x]) (by simp [y]) (by simp [z])
  · exact go 2 (by omega) ac.symm bc.symm ab hc ha hb (by simp [sym (x := c) (y := a), y]) (by simp [sym (x := c) (y := b), z]) (by simp [x])
  · exact go 1 (by omega) ac ab bc.symm ha hc hb (by simp [y]) (by simp [x]) (by simp [sym (x := c) (y := b), z])
  · exact go 1 (by omega) bc ab.symm ac.symm hb hc ha (by simp [z]) (by simp [sym (x := b) (y := a), x]) (by simp [sym (x := c) (y := a), y])
  · exact go 0 (by omega) ab ac bc ha hb hc (by simp [x]) (by simp [y]) (by simp [z])
end ThreeData
end Tammes
#print axioms Tammes.ThreeData.one_three
#print axioms Tammes.ThreeData.no_three
