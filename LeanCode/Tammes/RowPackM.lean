import Tammes.CertRow
import Tammes.MainTree
import Tammes.RowPackL
import Tammes.RowPackText

/-! # Many small trees of boxes in one module: what the parts of a packed tree prove, for all triangulations at once (worker F)

For a tree with thousands of certificates the module of its conclusion proves `pt` itself; for the hundred thousand small trees of 29 points this file proves it once. -/

namespace Tammes.CertK.Pack
open Row (T8 mkMr mapOK)
open Blk (Good)
variable {N : ℕ} [NeZero N] {c0 : ℝ} {T : T8} {F k y : ℕ} {EL : List (ℕ × ℕ)} {P : Row.Mr} {B n E : ℕ} {Aut : List (ℕ × ℕ × ℕ)} {L : List ℕ}

/-- a part of a packed tree: the box `y` is excluded if the boxes `L` at which the part ends are excluded -/
theorem pt_all (h0 : 0 ≤ c0) (h1 : c0 < 1) (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) (hP : P = mkMr N F EL) (ok : mapOK N F EL = true) (lab : labOK N (2 * N - 4) F = true)
    (auts : autsOK N (2 * N - 4) F Aut = true) (h : ∃ D, part T P N (2 * N - 4) E F (Aut.map Prod.fst) k D (Flat.bx B P.PZ E y) (bxs B P.PZ E L) = true)
    (hL : ∀ z ∈ L, Into c0 (triples N F) (Flat.bx B P.PZ E z) []) : Into c0 (triples N F) (Flat.bx B P.PZ E y) [] :=
  h.elim fun _ h => step (part_into (fun _ _ _ h Y s sep => Row.one_sound h0 h1 HT hP ok h Y s sep) lab auts h) hL
end Tammes.CertK.Pack
#print axioms Tammes.CertK.Pack.pt_all

/-! `pack_out 29 T.good 3` stands in the name space of a triangulation with the parts 0 to 2 and proves `out`: it is excluded. The numbers `c0_nonneg`, `c0_lt_one` belong to the number of points. -/
open Lean in
set_option hygiene false in
macro "pack_out " N:num T:ident k:num : command => do
  let E := Syntax.mkNumLit (toString (3 * N.getNat - 6)); let c (s : String) := mkIdent (.str (.mkSimple s!"N{N.getNat}") s)
  `(def In (y : ℕ) : Prop := Into $(c "c0") (triples $N M.F) (Tammes.CertK.Flat.bx M.B0 M.P.PZ $E y) []
    theorem pt : ∀ (k y : ℕ) (L : List ℕ), M.Pt k y L → (∀ z ∈ L, In z) → In y := fun _ _ _ h hL => Tammes.CertK.Pack.pt_all $(c "c0_nonneg") $(c "c0_lt_one") $T M.mp M.mok M.lab M.auts h hL
    pack_join "into" $k
    theorem out : SOut $(c "c0") (triples $N M.F) := out_of_into $(c "c0_lt_one") (by decide +kernel) into)
