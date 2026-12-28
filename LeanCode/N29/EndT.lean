import N29.Base
import Tammes.CertBoxSub
import Tammes.TreeDead

/-! # Trees of boxes with ends in a box that contains no configuration (worker F)

Some maps of 29 points have drawings with products a little above `c0`. The certificates of the tree do not exclude small boxes around them; another theorem does (`Dead c0 t R`, by a tree of cubic passes, worker D).
`leaf_dead`: an end of the tree inside `R` is excluded. `out_of_dead`: a tree that leads into boxes without a configuration excludes the triangulation. -/

namespace Tammes.CertK
variable {N : ℕ} [NeZero N] {c0 : ℝ} {t : List (Triple N)}
/-- no configuration is in the boxes that are left -/
theorem Into.of_dead {X : ℕ} {Xs : List ℕ} (i : Into c0 t X Xs) (d : ∀ Z ∈ Xs, Dead c0 t Z) : Into c0 t X [] := .empty fun Y σ s h => by
  obtain ⟨Z, m, σ', k⟩ := i Y σ s h
  exact d Z m Y σ' s k
/-- **a tree that ends in boxes without a configuration excludes the triangulation** -/
theorem out_of_dead {B : ℕ} {Xs : List ℕ} (h1 : c0 < 1) (root : rootOK N B = true) (i : Into c0 t B Xs) (d : ∀ Z ∈ Xs, Dead c0 t Z) : SOut c0 t := out_of_into h1 root (i.of_dead d)
end Tammes.CertK

namespace N29
open Tammes Tammes.CertK
/-- a box `X` inside a box `Z` without a configuration -/
theorem leaf_dead {t : List (Triple 29)} {X Z : ℕ} (d : Dead c0 t Z) (h : subB 407 X Z = true) : Into c0 t X [] := .empty (d.of_sub (by norm_num) h)
end N29
#print axioms Tammes.CertK.out_of_dead
#print axioms N29.leaf_dead
