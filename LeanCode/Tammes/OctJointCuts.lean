import Tammes.OctJointOk
import Tammes.HubPrice

/-! # Cuts with JOINT in the search with degrees 4 to 8 and a hub of degree 8 or 9 (worker E)

`RowsJ9`, `rowsJ9`: statement (1) for a table of prices, for triangulations with degrees 4 to 9; a star of degree 8 has a price (entry 4 of `V.L`), a star of degree 9 has none.
`nocutsJ`: the test `cutJ` (Tammes/OctJointK.lean) never applies to a part of the
triangulation of a hull, or of its mirror image. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open BoxK (fld Tr)
open CertK (InF and2_iff fast_force all_iff fld_lt)
variable {nv : ℕ} {T : Atlas nv}

/-- the form of `RowsJ` for degrees 4 to 9 -/
def RowsJ9 (c0 : ℝ) (nv : ℕ) (P : Pm) (V : Vl) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) → (∀ x u, T.edge x u → 0 ≤ pcI T c0 R g P (fun _ => False) x u) ∧ POk8 V T c0 R g P
theorem RowsJ9.eight {c0 : ℝ} {P : Pm} {V : Vl} (h : RowsJ9 c0 nv P V) : RowsJ8 c0 nv P V := fun T Y R g H r => h T Y R g H fun v => ⟨(r v).1, (r v).2.trans (by norm_num)⟩

section rows
variable {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {m : ℕ} {l d : List ℕ} {L : List BoxK.Bb}

/-- **Statement (1) for a table**, for triangulations with degrees 4 to 9: the hypotheses of `rowsJ`, a row for the star of degree 8, and no price for a star of degree 9 -/
theorem rowsJ9 (G : Good c0 m l P.L) (B : base P = true) {V : Vl} {S : List Sg} {W0 W1 W2 W3 : List (List Rw)} (hS : ∀ r ∈ S, SgJ c0 nv P r)
    (h0 : ∀ l ∈ W0, ∀ r ∈ l, RwJ c0 nv P r) (h1 : ∀ l ∈ W1, ∀ r ∈ l, RwJ c0 nv P r) (h2 : ∀ l ∈ W2, ∀ r ∈ l, RwJ c0 nv P r) (h3 : ∀ l ∈ W3, ∀ r ∈ l, RwJ c0 nv P r)
    (cS : covS V S = true) (k0 : covD V.R0 64 4 W0 = true) (k1 : covD V.R1 256 5 W1 = true) (k2 : covD V.R2 1024 6 W2 = true) (k3 : covD V.R3 4096 7 W3 = true)
    {r8 : Sg} (h8 : SgJ c0 nv P r8) (n8 : r8.n = 4) (s8 : f64 V.L 4 ≤ r8.s) (z9 : f64 V.L 5 = 0) : RowsJ9 c0 nv P V := by
  intro T Y R g H reg
  have cl (v) (l : (T.nbr v).card ≤ 7) : cd T v < 4 := by have := reg v; unfold cd; omega
  have ca (v) : (T.nbr v).card = cd T v + 4 := by have := reg v; unfold cd; omega
  have C (I : Fin nv → Prop) : Cost T (pcI T c0 R g P I) := ⟨fun _ _ k => pcI_rot H k, fun _ _ k => pcI_pos G B H k⟩
  refine ⟨fun x u k => pcI_pos G B H k, fun v => ?_, fun v u e l7 n7 => ?_⟩
  · rcases Nat.lt_or_ge 7 (T.nbr v).card with l7 | l7
    · rcases Nat.lt_or_ge 8 (T.nbr v).card with l8 | l8
      · have e : (T.nbr v).card = 9 := le_antisymm (reg v).2 l8
        rw [e, show 9 - 4 = 5 from rfl, z9, Nat.cast_zero]
        exact st_nonneg (C _) v
      · have e : (T.nbr v).card = 8 := le_antisymm l8 l7
        rw [e, show 8 - 4 = 4 from rfl]
        exact (Nat.cast_le.mpr s8).trans (h8 T Y R g H v (by rw [e, n8]))
    show (f64 V.L (cd T v) : ℝ) ≤ _
    obtain ⟨r, hr, h⟩ := exL_iff (all_iff.mp cS _ (cl v l7))
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have h1 : r.n = cd T v := Nat.eq_of_beq_eq_true h1
    have h2 : f64 V.L (cd T v) ≤ r.s := Nat.le_of_ble_eq_true h2
    exact (Nat.cast_le.mpr h2).trans (hS r hr T Y R g H v (by rw [ca, h1]))
  · have q (W : List (List Rw)) (hW : ∀ l ∈ W, ∀ r ∈ l, RwJ c0 nv P r) : ∀ l' ∈ W, ∀ r ∈ l', ∀ z, Turn z r.w → (z = wd T v u → (r.s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v) := by
      rintro l' hl r hr z ⟨k, hk⟩ rfl
      exact turn_j H (fun v => (reg v).1) (fun v => C _) (fun T' R' g' H' v' u' e' w => hW l' hl r hr T' _ R' g' H' v' u' e' w) e hk
    have z4 : ∀ a ∈ wd T v u, a < 4 := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact cl _ (n7 _ (lk_edge H.r e i))
    have fin (t d : ℕ) (W : List (List Rw)) (hW : ∀ l ∈ W, ∀ r ∈ l, RwJ c0 nv P r) (dd : (T.nbr v).card = d) (h : covD t (4 ^ (d - 1)) d W = true) :
        (f40 t (cod (wd T v u)) : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v := by
      rcases covD_ok (Q := fun z s => z = wd T v u → (s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v) (by have := reg v; omega) (q W hW) h (by rw [wd_len, dd]) z4 with h | ⟨s, hs, h⟩
      · rw [h, Nat.cast_zero, Rs_eq H.r (C _)]
        exact add_nonneg (st_nonneg (C _) v) (sum_nonneg fun x hx => sum_nonneg fun b hb => by
          split_ifs
          · exact (C _).pos _ _ (mem_nbr.mp hb)
          · exact le_rfl)
      · exact (Nat.cast_le.mpr hs).trans (h rfl)
    have hc := ca v
    have h4 := cl v l7
    obtain h | h | h | h : cd T v = 0 ∨ cd T v = 1 ∨ cd T v = 2 ∨ cd T v = 3 := by omega
    all_goals rw [h] at hc ⊢
    · exact fin _ 4 W0 h0 hc k0
    · exact fin _ 5 W1 h1 hc k1
    · exact fin _ 6 W2 h2 hc k2
    · exact fin _ 7 W3 h3 hc k3

end rows
end Tammes.Star

namespace Tammes.Big.C.L32.O.J
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo Hyp bud_ok8 RowsJ9 pcI RwJ HubO)
open StarK (Vl Pm Rw bud cod)
open Tammes.Bigg.Oct (NoCut)
open Tammes.Big.C.Jn (Jc)
open scoped Classical

theorem cutJj_ok {U : Vl} {Jj : Jc} {RH WH t N : ℕ} {G G' : Gr} {k : ℕ} {d : List ℕ} {S : ℕ} (h : cutJj U Jj RH WH t N G G' k d S = true) :
    ∃ Gg, (Gg = G ∨ Gg = G') ∧ ∃ nf FL R EN WL UL ET s LN CC H m YS r RR, joint U Jj RH WH t Gg N S nf FL R EN WL UL ET s LN CC H m YS r RR = true := by
  unfold cutJj at h
  obtain ⟨nf, d, h⟩ := pop_ok h
  obtain ⟨FL, d, h⟩ := pop_ok h
  obtain ⟨R, d, h⟩ := pop_ok h
  obtain ⟨EN, d, h⟩ := pop_ok h
  obtain ⟨WL, d, h⟩ := pop_ok h
  obtain ⟨UL, d, h⟩ := pop_ok h
  obtain ⟨ET, d, h⟩ := pop_ok h
  obtain ⟨s, d, h⟩ := pop_ok h
  obtain ⟨LN, d, h⟩ := pop_ok h
  obtain ⟨CC, d, h⟩ := pop_ok h
  obtain ⟨H, d, h⟩ := pop_ok h
  obtain ⟨m, d, h⟩ := pop_ok h
  obtain ⟨YS, d, h⟩ := pop_ok h
  obtain ⟨r, d, h⟩ := pop_ok h
  obtain ⟨RR, d, h⟩ := pop_ok h
  cases k with
  | zero => exact ⟨G, .inl rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  | succ k => exact ⟨G', .inr rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩

theorem cutJ_ok {U : Vl} {Jj : Jc} {HT t N : ℕ} {G G' : Gr} {d : List ℕ} {w : ℕ} (h : cutJ U Jj HT t N G G' d w = true) :
    cutO t N G G' d w = true ∨ ∃ WH k e, cutJj U Jj (StarK.f40 HT WH) WH t N G G' k e (Nat.shiftRight w 3) = true := by
  unfold cutJ at h
  obtain ⟨k, e, h⟩ := pop_ok h
  rw [force_eq, ite_eq, force_eq, force_eq, force_eq] at h
  split_ifs at h
  · exact .inl h
  · exact .inr ⟨_, _, _, h⟩

variable {nv HT t : ℕ} {T : Atlas nv} {c0 : ℝ} {U : Vl} {Q : Pm} {Jj : Jc} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ} {h : Fin nv}

theorem nocutJ (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsJ9 c0 nv Q U) (F2 : t = 8 → ∀ WH, HubO c0 nv Q WH (StarK.f40 HT WH)) (C : JOf Q Jj) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (tt : t = 8 ∨ t = 9) (r9 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9)
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8) (ht : T.Sphere) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) (σ : Fin nv → ℕ) : NoCut (cutJ U Jj HT t nv G G') T σ := by
  intro d w V φ Hs hK E Re
  rcases cutJ_ok hK with k | ⟨WH, k, e, k'⟩
  · exact nocutO h0 h1 O O' tt r9 reg ht deg M s σ d w V φ Hs k E Re
  · have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨hp, v⟩ := F1 T Y R g hy r9
    have b := bud_ok8 hy C.e deg n2 hB
    obtain ⟨Gg, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, m, YS, t', RR, hj⟩ := cutJj_ok k'
    rcases eg with rfl | rfl
    · exact joint_ok O (rd_ok E) Re ht tt r9 reg deg hy h0 C.e hp clq v (fun t8 => F2 t8 WH T Y R g hy fun v => (r9 v).1) C.S C.q C.b b hj
    · exact joint_ok O' (rd_ok E) Re ht tt r9 reg deg hy h0 C.e hp clq v (fun t8 => F2 t8 WH T Y R g hy fun v => (r9 v).1) C.S C.q C.b b hj

/-- **The tests ANGLE and JOINT never apply to a part of the triangulation of a hull, or of its mirror image.** `t = 8`: all degrees 4 to 8; `t = 9`: at most one vertex has degree 9. -/
theorem nocutsJ (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsJ9 c0 nv Q U) (F2 : t = 8 → ∀ WH, HubO c0 nv Q WH (StarK.f40 HT WH)) (C : JOf Q Jj) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (tt : t = 8 ∨ t = 9) (I : Geo c0 T) (r9 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9)
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8) (σ : Fin nv → ℕ) :
    NoCut (cutJ U Jj HT t nv G G') T σ ∧ NoCut (cutJ U Jj HT t nv G G') (Wide.flip T) σ := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  refine ⟨nocutJ h0 h1 F1 F2 C hB n2 O O' tt r9 reg H.sphere I.clique H.degsum H.toMetric s σ, ?_⟩
  refine nocutJ (T := Wide.flip T) h0 h1 F1 F2 C hB n2 O O' tt (fun v => r9 v) (fun v u => reg v u) (Wide.flip_sphere H.sphere r.pure) (fun x u y a b c => ?_) H.degsum (e ▸ H.toMetric.flip r) s σ
  rcases I.clique x u y a b c with t | t
  · exact .inr (Wide.tri_flip r t).rot.rot
  · exact .inl (Wide.tri_flip r t).rot.rot
end Tammes.Big.C.L32.O.J
