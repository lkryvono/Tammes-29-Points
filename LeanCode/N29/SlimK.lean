import N29.StarJ.Val
import N29.CG16K
import N29.CG32K
import N29.SlimA16
import N29.SlimA32
import Tammes.SlimPcutK
import Tammes.SlimAinst

/-! # The test of the cuts of 29 points: the fast checks PACK, ANGLE and JOINT (worker A), Init only

Kinds of a cut (first number of the list): 9: PACK without a list of faces `[9, r, RW, m, z]`; 0: PACK with the list of the faces; 1, 2: ANGLE with 16 and 32 levels; 3, 4: JOINT with 16 and 32 levels.
Soundness: N29/SlimCut.lean. -/

noncomputable section
namespace N29.Cut
open Tammes.Big.C

/-- the constants of JOINT for the table `N29.StarJ.F` -/
abbrev Jc : Jn.Jc := ⟨100, 1000, 78, 219623766, 8178677245⟩
abbrev KS0 : List Nat → Nat → Bool :=
  cutSkF (Slim16.angleF CG16.G) (Slim32.angleF CG32.G) (Slim16.jointF StarJ.VF Jc CG16.G) (Slim32.jointF StarJ.VF Jc CG32.G) StarJ.VF 29 Jc.B
/-- the test of a cut -/
abbrev KP0 : List Nat → Nat → Bool := cutPl StarJ.VF Jc.B KS0

end N29.Cut
end
