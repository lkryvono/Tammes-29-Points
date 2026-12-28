import N29.RefD

/-! # Reference for 29 points: all parts of the check except the matrix of the derivatives and its inverse -/

namespace N29
theorem ref1 : refData.ok1 = true := by decide +kernel
theorem ref4 : refData.ok4 = true := by decide +kernel
theorem ref5 : refData.ok5 = true := by decide +kernel
theorem ref6 : refData.ok6 = true := by decide +kernel
theorem ref7 : refData.ok7 = true := by decide +kernel
end N29
