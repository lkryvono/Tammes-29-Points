import Tammes.GenBlocks
import N29.Maps
import N29.Base

/-! # The 133925 triangulations with 29 vertices that the search leaves (written by work/C/n29/end29.py)

Number 0 is the triangulation `N29.faces` of the reference. The others are to be excluded one by one. -/

set_option maxRecDepth 100000
noncomputable section
namespace N29
open Tammes Tammes.Gen

/-- the triangulations 1 to 133924 -/
def left : List (List (Triple 29)) := mapsB 29 HB 1 (nH - 1)
theorem map0 : mapOf 29 (hullB 29 HB 0) = faces := by decide +kernel
theorem all_maps : mapsB 29 HB 0 nH = faces :: left := mapsB_cons map0

end N29
end
