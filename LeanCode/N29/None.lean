import N29.None.All

/-! # 29 points: no 30 points at this cutoff

Proved directly (N29/None/*): 31 points do not fit, a hull of 30 points has degrees 4 to 8 with at most one vertex of degree 8, and prices together with a small search and 43 small trees
exclude it. The theorem for 30 points is not used. -/

namespace N29
open Tammes

theorem none30 : SNone 30 c0 := No30.none30

end N29
#print axioms N29.none30
