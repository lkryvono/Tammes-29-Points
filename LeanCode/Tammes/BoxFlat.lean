import Lean
import Tammes.BoxFlatK

/-! # Box trees with one number for a leaf, read from the packed text of `Tammes/FaceBoxPack.lean` (worker E)

`box_flat t Q "..."` is `box_pack t Q "..."` for stars with their second ring, but the leaves are written with `fR` and the nodes with `fN` (Tammes/BoxFlatK.lean). Nothing here is trusted: the kernel
checks the tree. The code that reads the text is that of worker B. -/

namespace Tammes.BoxK.Flat
open Lean Meta Elab Command
private def decl (nm : Name) (t v : Expr) : CommandElabM Unit := do
  let nm := (← getCurrNamespace) ++ nm
  liftCoreM <| addDecl (.defnDecl { name := nm, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
  modifyEnv fun env => addNoncomputable env nm
private structure Rp where
  (b : ByteArray) (i Q : Nat)
private abbrev PM := StateM Rp
private def dg : PM Nat := modifyGet fun s => let x := (s.b.get! s.i).toNat; (if x > 92 then x - 36 else x - 35, { s with i := s.i + 1 })
private partial def va : PM Nat := do let x ← dg; if x < 45 then return x else return x - 45 + 45 * (← va)
private def sg : PM Int := do let z ← va; return if z % 2 = 0 then (z / 2 : Nat) else -((z / 2 : Nat) + 1 : Int)
private def mu : PM Nat := return (1048576 + (← sg)).toNat
private def eg : PM Nat := do
  let f ← dg
  let n ← if f % 2 = 0 then pure 0 else va
  let q ← match f / 2 % 3 with | 0 => pure 0 | 1 => return (← tr f n (← get).Q) | _ => va
  tr f n q
where tr (f n q : Nat) : PM Nat := do
  match f / 6 with
  | 0 => return n + q * 65536
  | 1 => return n + q * 65536 + (← va) * 4294967296
  | _ => return n + q * 65536 + (← va) * 281474976710656
private def bd (k : Nat) : PM Nat := return (1099511627776 + (← sg) * (2 ^ k : Nat)).toNat
/-- `n` numbers with `w` bits as one number -/
private def fields (w n : Nat) (f : PM Nat) : PM Expr := do
  let mut x := 0
  for i in [0:n] do
    let a ← f
    x := x + a <<< (w * i)
  return mkRawNatLit x
private def leaf (we de : Expr) (d s : Nat) : PM Expr := do
  let x ← fields 24 (d + 1) mu; let y ← fields 64 (3 * d + s) eg; let e ← dg; let z ← fields 48 (2 * d + s) (bd e)
  return mkApp5 (mkConst ``fR) we de x y z
private partial def tree (lf : PM Expr) : PM Expr := do
  if (← dg) = 1 then return mkApp2 (mkConst ``Tr.lf) (mkConst ``Lr) (← lf)
  let p ← va; let c ← va; let a ← tree lf; let b ← tree lf
  return mkApp4 (mkConst ``fN) (mkConst ``Lr) (mkRawNatLit (p + 1024 * c)) a b
elab "box_flat " nm:ident q:num s:str : command => do
  let b := s.getString.toUTF8
  let g : PM Expr := do
    let _ ← dg; let d ← va; let w ← (List.range d).mapM fun _ => va
    let nat := mkConst ``Nat
    let we := w.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) nat (mkRawNatLit a) l) (mkApp (mkConst ``List.nil [.zero]) nat)
    tree (leaf we (mkRawNatLit d) d w.sum)
  let (e, s) := g.run ⟨b, 0, q.getNat⟩
  unless s.i = b.size do throwError "tree {nm.getId}: {s.i} of {b.size} characters"
  decl nm.getId (mkApp (mkConst ``Tr) (mkConst ``Lr)) e
end Tammes.BoxK.Flat
