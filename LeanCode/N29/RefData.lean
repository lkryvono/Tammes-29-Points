import N29.RefA
import N29.RefB
import N29.RefC

/-! # Reference for 29 points: the whole check -/

namespace N29
open Tammes.RefK

theorem refData_ok : refData.check = true := by rw [Data.check, ref1, ref2, ref3, ref4, ref5, ref6, ref7]; rfl

end N29
