import Tammes.GenBlocks
import N29.B.MapsE18
import N29.Base

/-! # The 2293 triangulations with 29 vertices that the search from a vertex of degree 8 leaves (written by work/e/o29/l8/final8.py) -/

noncomputable section
namespace N29
open Tammes Tammes.Gen
/-- the number of triangulations with a vertex of degree 8 -/
abbrev nH8 : Nat := 2293
/-- the block `b` -/
abbrev HB8 : Nat → Nat := HBe18
/-- the triangulations with a vertex of degree 8 -/
def left8 : List (List (Triple 29)) := mapsB 29 HB8 0 nH8
end N29
end
