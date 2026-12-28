import Tammes.ColBulk8
import N29.ColFin
import N29.Opp
import N29.Base
import Tammes.StarSlack

/-! # The new colour test for 29 points: what the theorems about all classes need

`hF`, `wts`, `tab`: the hypotheses of `Tammes.ColB.found_allC` and `Tammes.Big.W.found8N` for `newF` (N29/ColFin.lean). `never`: the test `J29` accepts no finished state that is a clique hull or its mirror image. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace N29.Fin
open Finset Tammes Tammes.ColB Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK
open Tammes.Wide (symQ qf mapOf)
open Tammes.Big (Never JB)
open Tammes.Big.W (GoodB)

theorem hF : ∀ C F w, newF C F w = true → colB (ct 29 54) 29 54 R 151944914 20588741 41589258 351243933 366067827 C F w = true := fun C F w h => by rwa [newF_eq] at h
theorem wts : Tammes.ColB.Wts VN 151944914 20588741 41589258 351243933 366067827 :=
  wts_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem tab : Tammes.ColB.Tab StarJ.Q2 R := R_eq ▸ tab_shl StarJ.Q2
theorem symQ2 : symQ StarJ.Q2 = true := by decide +kernel
theorem hVN : ∀ i < 4, Opp.V (4 + i) = -(qf VN i : ℤ) := by decide +kernel

theorem prices (T : Atlas 29) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 StarJ.Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = StarJ.Q2 := by decide +kernel
  rw [← e]; exact Opp.prices H s

/-- **The test accepts no finished state of a hull**, if the hull is not in the list. -/
theorem never {HB : ℕ → ℕ} {nH : ℕ} {T : Atlas 29} (G : Tammes.Star.Geo c0 T) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * 29) (good : GoodB 29 HB nH)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (mapOf 29 (Gen.hullB 29 HB k)) ∧ ¬Shows T.flip σ (mapOf 29 (Gen.hullB 29 HB k))) :
    Never (J29 (JB 29 StarJ.Q2 VN HB nH)) T ∧ Never (J29 (JB 29 StarJ.Q2 VN HB nH)) (Wide.flip T) :=
  never_JC2 (by norm_num) (by norm_num) (by norm_num) r deg symQ2 hVN (prices T G) good wts tab hF no
end N29.Fin
