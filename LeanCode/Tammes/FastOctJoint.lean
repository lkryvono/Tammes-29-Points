import Tammes.OctJointK
import Tammes.FastOctCut

/-! # The kernel check JOINT for degrees 4 to 8, written out for the kernel (worker E)

`cutJF` is the test `cutJ` of Tammes/OctJointK.lean with all small definitions written out; `cutJF_eq` is the proof that nothing has changed. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C.L32.O.J

write_out jointF := joint keep [HM]
write_out cutJF := cutJ keep [HM] using [angle => angleOF, joint => jointF]
theorem cutJF_eq : @cutJF = @cutJ := by by_kernel_rfl
theorem cutJF_apply (V : Tammes.StarK.Vl) (J : Jn.Jc) (HT t N : Nat) (G G' : Gr) : cutJF V J HT t N G G' = cutJ V J HT t N G G' := by rw [cutJF_eq]

end Tammes.Big.C.L32.O.J
