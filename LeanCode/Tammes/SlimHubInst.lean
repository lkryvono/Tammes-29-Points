import Tammes.SlimInst
import Tammes.SlimHubA

/-! # The test of a cut from a vertex of degree 8 with the faster checks, written out for the kernel (worker E), Init only

`cutHF` is `cutH` (Tammes/SlimHubA.lean); the checks for ANGLE and JOINT are arguments. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C
write_out cutHF := cutH keep []
theorem cutHF_eq : @cutHF = @cutH := by by_kernel_rfl
end Tammes.Big.C
