import Tammes.SlimHubOk
import Tammes.SlimAcuts
import Tammes.JointCuts8H

/-! # The cuts from a vertex of degree 8 with the faster checks are sound (worker E)

`nocutsH`: the statement of `nocuts8H` (Tammes/JointCuts8H.lean) for `cutH` with two checks that are `Sl.angle8S` and two that are `Sl.joint8hS` for the two grids. Written by work/e/o29/slim/mk3.py. -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo Hyp bud_ok8 RowsJ8 pcI)
open StarK (Vl Pm bud cod)
open Tammes.Big.W (NoCut)
open Jn (Jc)
open scoped Classical

/-- the check `A` is `angle8S` for the grid `G` with the rows `l`, with tables of `g` levels -/
structure ATab8 (A : AChk) (G : Gr) (m : ℕ) (l : List ℕ) : Prop where
  ex : ∃ (g : ℕ) (B : List (List ℕ)) (T0 : List Sl.T8), 3 ≤ g ∧ B.flatten = l ∧ (∀ L ∈ B, L.length ≤ g) ∧ T0.length = B.length ∧ A = Sl.angle8S g (Sl.core (Sl.tabs m B) T0) Sl.Q G
/-- the check `P` is `joint8hS` for the grid `G` with the rows `l`, with tables of `g` levels -/
structure JTabH (P : ℕ → ℕ → JChk) (V : Vl) (J : Jc) (G : Gr) (m : ℕ) (l : List ℕ) : Prop where
  ex : ∃ (g : ℕ) (B : List (List ℕ)) (T0 : List Sl.T8), 3 ≤ g ∧ B.flatten = l ∧ (∀ L ∈ B, L.length ≤ g) ∧ T0.length = B.length ∧ P = Sl.joint8hS g (Sl.core (Sl.tabs m B) T0) Sl.Q V J G

theorem cutA8_ok {A A' : AChk} {N : ℕ} {d : List ℕ} {S : ℕ} (h : cutA8 A A' N d S = true) :
    ∃ Ag, (Ag = A ∨ Ag = A') ∧ ∃ nf FL R EN WL UL ET s LN CC H, Ag N S nf FL R EN WL UL ET s LN CC H = true := by
  unfold cutA8 at h
  obtain ⟨k, d, h⟩ := pop_ok h
  obtain ⟨nf, d, h⟩ := pop_ok h
  obtain ⟨FL, d, h⟩ := pop_ok h
  obtain ⟨r, d, h⟩ := pop_ok h
  obtain ⟨e, d, h⟩ := pop_ok h
  obtain ⟨a, d, h⟩ := pop_ok h
  obtain ⟨b, d, h⟩ := pop_ok h
  obtain ⟨ET, d, h⟩ := pop_ok h
  obtain ⟨s, d, h⟩ := pop_ok h
  obtain ⟨LN, d, h⟩ := pop_ok h
  obtain ⟨CC, d, h⟩ := pop_ok h
  obtain ⟨H, d, h⟩ := pop_ok h
  cases k with
  | zero => exact absurd h (by simp)
  | succ k => cases k with
    | zero => exact ⟨A, .inl rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩
    | succ k => exact ⟨A', .inr rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩

theorem cutH_ok {A A' : AChk} {P P' : ℕ → ℕ → JChk} {HT N : ℕ} {d : List ℕ} {S : ℕ} (h : cutH A A' P P' HT N d S = true) :
    cutA8 A A' N d S = true ∨ ∃ WH k e, cutSlj (P (StarK.f40 HT WH) WH) (P' (StarK.f40 HT WH) WH) N k e S = true := by
  unfold cutH at h
  obtain ⟨k, e, h⟩ := pop_ok h
  rw [force_eq, ite_eq, force_eq, force_eq] at h
  split_ifs at h
  · exact .inl h
  · exact .inr ⟨_, _, _, h⟩

variable {nv HT : ℕ} {T : Atlas nv} {c0 : ℝ} {A A' : AChk} {P P' : ℕ → ℕ → JChk} {U : Vl} {Q : Pm} {Jj : Jc} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ} {h : Fin nv}

theorem nocutH (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsJ8 c0 nv Q U) (F2 : ∀ WH, HubJ c0 nv Q WH (StarK.f40 HT WH)) (C : JOf Q Jj) (JS : Jj.S ≤ 1048576) (Jq : Jj.q ≤ 1048576) (Jb : Jj.b ≤ 2 ^ 60) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (hA : ATab8 A G m l) (hA' : ATab8 A' G' m' l') (hP : JTabH P U Jj G m l) (hP' : JTabH P' U Jj G' m' l') (ht : T.Sphere) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (h8 : (T.nbr h).card = 8)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) : NoCut (cutH A A' P P' HT nv) T := by
  intro d w V φ Hs hK E Re
  have r8 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := fun v => by
    by_cases c : v = h
    · rw [c, h8]; norm_num
    · have := reg v c; omega
  have rg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v u hu hv => by
    have e : u = h := by by_contra c; have := reg u c; omega
    exact reg v (e ▸ hv)
  rcases cutH_ok hK with k | ⟨WH, k, e, k'⟩
  · obtain ⟨Ag, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, hj⟩ := cutA8_ok k
    rcases eg with rfl | rfl
    · obtain ⟨gl, B, T0, g3, b1, b2, b3, rfl⟩ := hA.ex
      exact Jn.angle8S_ok g3 b1 b2 b3 O E Re ht (fun v => (r8 v).2) rg deg M s h0 h1 hj
    · obtain ⟨gl, B, T0, g3, b1, b2, b3, rfl⟩ := hA'.ex
      exact Jn.angle8S_ok g3 b1 b2 b3 O' E Re ht (fun v => (r8 v).2) rg deg M s h0 h1 hj
  · have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨hp, v⟩ := F1 T Y R g hy r8
    have b := bud_ok8 hy C.e deg n2 hB
    obtain ⟨Pp, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, m, YS, t, RR, hj⟩ := cutSlj_ok k'
    rcases eg with rfl | rfl
    · obtain ⟨gl, B, T0, g3, b1, b2, b3, rfl⟩ := hP.ex
      exact Jn.joint8hS_ok g3 b1 b2 b3 JS Jq Jb O E Re ht (fun v => (r8 v).2) rg deg hy h0 C.e hp clq v (F2 WH T Y R g hy r8 rg) C.S C.q C.b b hj
    · obtain ⟨gl, B, T0, g3, b1, b2, b3, rfl⟩ := hP'.ex
      exact Jn.joint8hS_ok g3 b1 b2 b3 JS Jq Jb O' E Re ht (fun v => (r8 v).2) rg deg hy h0 C.e hp clq v (F2 WH T Y R g hy r8 rg) C.S C.q C.b b hj

/-- **The tests ANGLE and JOINT never apply to a part of the triangulation of a hull with one vertex of degree 8, and not to a part of its mirror image.** -/
theorem nocutsH (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsJ8 c0 nv Q U) (F2 : ∀ WH, HubJ c0 nv Q WH (StarK.f40 HT WH)) (C : JOf Q Jj) (JS : Jj.S ≤ 1048576) (Jq : Jj.q ≤ 1048576) (Jb : Jj.b ≤ 2 ^ 60) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (hA : ATab8 A G m l) (hA' : ATab8 A' G' m' l') (hP : JTabH P U Jj G m l) (hP' : JTabH P' U Jj G' m' l') (I : Geo c0 T) (h8 : (T.nbr h).card = 8) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    NoCut (cutH A A' P P' HT nv) T ∧ NoCut (cutH A A' P P' HT nv) (Wide.flip T) := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  refine ⟨nocutH h0 h1 F1 F2 C JS Jq Jb hB n2 O O' hA hA' hP hP' H.sphere I.clique h8 reg H.degsum H.toMetric s, ?_⟩
  refine nocutH (h := h) h0 h1 F1 F2 C JS Jq Jb hB n2 O O' hA hA' hP hP' (Wide.flip_sphere H.sphere r.pure) (fun x u y a b c => ?_) h8 (fun v => reg v) H.degsum (e ▸ H.toMetric.flip r) s
  rcases I.clique x u y a b c with t | t
  · exact .inr (Wide.tri_flip r t).rot.rot
  · exact .inl (Wide.tri_flip r t).rot.rot
end Tammes.Big.C
