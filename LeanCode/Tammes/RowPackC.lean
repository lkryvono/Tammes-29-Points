module

public meta import Tammes.RowPackText
public meta import Tammes.RowMapText
public import Tammes.RowMapText
public import Tammes.RowPackText
public import Tammes.RowPackK

/-! # `pack_tail`: what the parts of a packed tree say, for many triangulations in one module (worker F)

`pack_tail 29 T` stands behind `packed`, `row_map1`, `Aut` and `row_base` in the name space of a triangulation and declares `chk`, `Pt`, `mk`, `lab`, `auts` (as written out in the modules of the large trees); `T` is a record of
eight tables. `pack_plain 29 T`: the same for a triangulation without symmetries, with `Aut := []`. -/

public meta section
open Lean
set_option hygiene false in
macro "pack_tail " N:num T:ident : command => do
  let n := Syntax.mkNumLit (toString (2 * N.getNat - 4)); let E := Syntax.mkNumLit (toString (3 * N.getNat - 6))
  `(def chk (k y : Nat) (L : List Nat) (D : Nat) : Bool := Tammes.CertK.Pack.part $T P $N $n $E F (Aut.map Prod.fst) k D (Tammes.CertK.Flat.bx B0 P.PZ $E y) (Tammes.CertK.Pack.bxs B0 P.PZ $E L)
    def Pt (k y : Nat) (L : List Nat) : Prop := ∃ D, chk k y L D = true
    theorem mk {k y : Nat} {L : List Nat} {D : Nat} (h : chk k y L D = true) : Pt k y L := ⟨D, h⟩
    theorem lab : Tammes.CertK.labOK $N $n F = true := ker%
    theorem auts : Tammes.CertK.autsOK $N $n F Aut = true := ker%)
