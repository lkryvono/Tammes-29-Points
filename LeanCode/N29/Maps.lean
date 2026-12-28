import N29.B.MapsO44

/-! # The list of the triangulations that the search leaves, in blocks of 128 (written by work/C/n29/end29.py), Init only

`HB b`: the triangulations `128 b, …, 128 b + 127`. -/

noncomputable section
namespace N29
/-- the number of triangulations; number 0 is the reference -/
abbrev nH : Nat := 133925
/-- the block `b` -/
abbrev HB : Nat → Nat := HBo44
end N29
end
