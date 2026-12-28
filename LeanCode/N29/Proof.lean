import N29.Flip
import N29.R0
import N29.L.All
import N29.L.Search8
import N29.COutL
import N29.Exc
import N29.Oct.Search3
import N29.Oct.Out

/-! # 29 points: the theorem

All parts of `tammes29_good` (N29/Flip.lean) are proved here or in the imported files:

* `search`, `search8`, `search9`, `search88`, `Oct.search3`: the five searches; each says that the triangulation of a configuration with small distances is in a list;
* `R0.near`: the triangulation of the best configuration leads to its neighbourhood;
* `goodLeft`: the other triangulations with degrees 4 to 7. Three of them differ from that of the best configuration by one or two exchanged edges, and their boxes lead to its neighbourhood, too
  (`R7.good`, `R26018.good`, `R22.good`); all others do not belong to a configuration;
* `outLeft8`, `Oct.out`: the triangulations of the other lists do not belong to a configuration. -/

noncomputable section
namespace N29
open Tammes Hull27

/-- **The other triangulations with degrees 4 to 7: every configuration agrees with the best one, or there is none** -/
theorem goodLeft : ∀ l ∈ left, Good29 l := goodL

/-- **The triangulations with one vertex of degree 8 are excluded** -/
theorem outLeft8 : ∀ l ∈ left8, SOut c0 l := outEL

/-- **Tammes' problem for 29 points** -/
theorem tammes29 : Tammes29 :=
  tammes29_good none30 search search8 search9 search88 Oct.search3 R0.near goodLeft (fun l h => good_of_out (outLeft8 l h)) (fun l h => good_of_out (Oct.out l h))
    (fun l h => good_of_out (Oct.out l h)) fun l h => good_of_out (Oct.out l h)

end N29
end
#print axioms N29.tammes29
