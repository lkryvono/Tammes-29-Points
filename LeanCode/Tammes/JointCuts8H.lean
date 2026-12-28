import Tammes.JointCuts8
import Tammes.JointOk8H

/-! # Cuts with JOINT and a price of the star of the vertex of degree 8 (worker E)

`HubJ`: the price `RH` of a star of degree 8 with its second ring, for the word with the code `WH`. `nocuts8H`: `cutJ8h` never applies to a part of the triangulation of a hull with one vertex of
degree 8, or of its mirror image, as `nocuts8J` of Tammes/JointCuts8.lean (worker C). Written by work/e/h8/mk4.py. -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo Hyp bud_ok8 RowsJ8 pcI)
open StarK (Vl Pm bud cod)
open Tammes.Big.W (NoCut)
open Jn (Jc joint8h)
open scoped Classical

theorem cutJj8h_ok {U : Vl} {Jj : Jc} {RH WH N : ℕ} {G G' : Gr} {k : ℕ} {d : List ℕ} {S : ℕ} (h : cutJj8h U Jj RH WH N G G' k d S = true) :
    ∃ Gg, (Gg = G ∨ Gg = G') ∧ ∃ nf FL R EN WL UL ET s LN CC H m YS r RR, joint8h U Jj RH WH Gg N S nf FL R EN WL UL ET s LN CC H m YS r RR = true := by
  unfold cutJj8h at h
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

theorem cutJ8h_ok {U : Vl} {Jj : Jc} {HT N : ℕ} {G G' : Gr} {d : List ℕ} {S : ℕ} (h : cutJ8h U Jj HT N G G' d S = true) :
    cutK8 N G G' d S = true ∨ ∃ WH k e, cutJj8h U Jj (StarK.f40 HT WH) WH N G G' k e S = true := by
  unfold cutJ8h at h
  obtain ⟨k, e, h⟩ := pop_ok h
  rw [force_eq, ite_eq, force_eq, force_eq] at h
  split_ifs at h
  · exact .inl h
  · exact .inr ⟨_, _, _, h⟩

variable {nv HT : ℕ} {T : Atlas nv} {c0 : ℝ} {U : Vl} {Q : Pm} {Jj : Jc} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ} {h : Fin nv}

/-- **A price of the star of a vertex of degree 8 with its second ring**: `RH` for all stars whose neighbours have the degrees with the code `WH` -/
def HubJ (c0 : ℝ) (nv : ℕ) (P : Pm) (WH RH : ℕ) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (Star.mark T) →
  (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) → (∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) →
  ∀ v u, T.edge v u → (T.nbr v).card = 8 → cod (Star.wd T v u) = WH → (RH : ℝ) ≤ Star.Rs T (pcI T c0 R g P fun y => y = v ∨ T.edge v y) v

theorem nocut8H (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsJ8 c0 nv Q U) (F2 : ∀ WH, HubJ c0 nv Q WH (StarK.f40 HT WH)) (C : JOf Q Jj) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (ht : T.Sphere) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (h8 : (T.nbr h).card = 8)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) : NoCut (cutJ8h U Jj HT nv G G') T := by
  intro d w V φ Hs hK E Re
  rcases cutJ8h_ok hK with k | ⟨WH, k, e, k'⟩
  · exact nocut8 h0 h1 O O' ht h8 reg deg M s d w V φ Hs k E Re
  · have r8 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := fun v => by
      by_cases c : v = h
      · rw [c, h8]; norm_num
      · have := reg v c; omega
    have rg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v u hu hv => by
      have e : u = h := by by_contra c; have := reg u c; omega
      exact reg v (e ▸ hv)
    have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨hp, v⟩ := F1 T Y R g hy r8
    have b := bud_ok8 hy C.e deg n2 hB
    obtain ⟨Gg, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, m, YS, t, RR, hj⟩ := cutJj8h_ok k'
    rcases eg with rfl | rfl
    · exact Jn.joint_ok8h O E Re ht (fun v => (r8 v).2) rg deg hy h0 C.e hp clq v (F2 WH T Y R g hy r8 rg) C.S C.q C.b b hj
    · exact Jn.joint_ok8h O' E Re ht (fun v => (r8 v).2) rg deg hy h0 C.e hp clq v (F2 WH T Y R g hy r8 rg) C.S C.q C.b b hj

/-- **The tests ANGLE and JOINT never apply to a part of the triangulation of a hull with one vertex of degree 8, and not to a part of its mirror image.** -/
theorem nocuts8H (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsJ8 c0 nv Q U) (F2 : ∀ WH, HubJ c0 nv Q WH (StarK.f40 HT WH)) (C : JOf Q Jj) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (I : Geo c0 T) (h8 : (T.nbr h).card = 8) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    NoCut (cutJ8h U Jj HT nv G G') T ∧ NoCut (cutJ8h U Jj HT nv G G') (Wide.flip T) := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  refine ⟨nocut8H h0 h1 F1 F2 C hB n2 O O' H.sphere I.clique h8 reg H.degsum H.toMetric s, ?_⟩
  refine nocut8H (h := h) h0 h1 F1 F2 C hB n2 O O' (Wide.flip_sphere H.sphere r.pure) (fun x u y a b c => ?_) h8 (fun v => reg v) H.degsum (e ▸ H.toMetric.flip r) s
  rcases I.clique x u y a b c with t | t
  · exact .inr (Wide.tri_flip r t).rot.rot
  · exact .inl (Wide.tri_flip r t).rot.rot
end Tammes.Big.C
