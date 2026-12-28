import N29.LocK0
import N29.LocK1
import N29.LocK2

/-! # The kernel checks of the local certificate for 29 points (28 points of the core) -/

namespace N29
open Tammes.Loc.K
theorem loc1 : LocData.inst.ok1 = true := Inst.ok1_of_rest (Inst.rest_step loc1_0 (Inst.rest_step loc1_1 (Inst.rest_step loc1_2 (by decide +kernel))))
theorem loc2 : LocData.inst.ok2 = true := by decide +kernel
theorem loc3 : LocData.inst.ok3 = true := by decide +kernel
theorem loc4 : LocData.inst.holesOk LocData.holes = true := by decide +kernel
end N29
