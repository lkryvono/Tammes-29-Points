module

public meta import Tammes.RowPackText
public import Tammes.RowPackText

/-! # Packets of a large tree of boxes: `pack_close` and `pack_tree` (worker F)

A large tree of boxes comes in packets. A packet begins at some boxes and leaves some boxes open; every open box is the beginning of a later packet.

`pack_close M "17 23"`, after `pack_boxes` and `pack_parts`, proves for the part 17 the theorem `z17 : ∀ In, Step M.Pt In → In b0 → In b3 → In b17`; here `b0`, `b3` are the open boxes that are reached
from `b17` (the boxes without a part `h<i>`), and `In` is any property that goes from the boxes of a list to the box above them. So a packet needs neither Mathlib nor the meaning of a box.

`pack_tree "into" N29.Tr "R7P0000 R7P0001"`, in the module of the triangulation with its `In` and `pt`, joins the packets `N29.Tr.R7P0000`, …: an open box is found among the beginnings of the packets by its number. It proves
`into : In b` for the first box of the first packet in the list.

This program only writes terms. It is not trusted: the kernel checks every theorem. -/

public section
namespace Tammes.CertK.Pack

/-- the property `In` goes from the boxes of a list to the box above them -/
def Step (Pt : Nat → Nat → List Nat → Prop) (In : Nat → Prop) : Prop := ∀ (k y : Nat) (L : List Nat), Pt k y L → (∀ z ∈ L, In z) → In y
theorem cl0 (P : Nat → Prop) : ∀ z ∈ ([] : List Nat), P z := fun _ h => absurd h List.not_mem_nil
theorem cl1 (P : Nat → Prop) (y : Nat) (L : List Nat) (h : P y) (hL : ∀ z ∈ L, P z) : ∀ z ∈ y :: L, P z := fun z hz =>
  match List.mem_cons.mp hz with
  | .inl e => e ▸ h
  | .inr m => hL z m

end Tammes.CertK.Pack
end

public meta section
open Lean Elab Command

namespace Tammes.CertK.Pack.Text

/-- the elements of a list that is written out -/
def elems (l : Expr) : Array (Expr × Expr) := Id.run do
  let mut l := l; let mut L := #[]
  while l.isAppOf ``List.cons do
    L := L.push (l.getAppArgs[1]!, l.appArg!)
    l := l.appArg!
  return L

elab "pack_close " M:ident t:str : command => do
  let ns ← getCurrNamespace; let env ← getEnv; let M ← mapName M.getId
  let nat := mkConst ``Nat; let Pt := mkConst (M ++ `Pt)
  for r in t.getString.splitOn " " do
    if r.isEmpty then continue
    let r := r.toNat!
    -- the parts below `r` and the open boxes among them, in the order of their numbers
    let mut need := (Array.replicate (r + 1) false).set! r true
    let mut opens : Array Nat := #[]
    for j in [0:r + 1] do
      let i := r - j
      if !need[i]! then continue
      match env.find? (nm ns "h" i) with
      | none => opens := opens.push i
      | some z =>
        for (y, _) in elems z.type.getAppArgs[2]! do
          let .const (.str _ y') _ := y | throwError "part {i}"
          let k := (y'.drop 1).toString.toNat!
          unless k < i do throwError "part {i} ends at {y'}"
          need := need.set! k true
    opens := opens.reverse; let m := opens.size
    if need[r]! && opens.contains r then throwError "part {r} is missing"
    -- inside: `In` is the variable `m + 1`, the step `m`, the open box number `k` in the list `m - 1 - k`
    let In := mkBVar (m + 1); let st := mkBVar m; let no := mkApp (mkConst ``cl0) In; let al := mkApp (mkConst ``cl1) In
    let mut P : Array Expr := Array.replicate (r + 1) (mkBVar 0)
    for k in [0:m] do P := P.set! opens[k]! (mkBVar (m - 1 - k))
    for i in [0:r + 1] do
      if !need[i]! || opens.contains i then continue
      let a := (env.find? (nm ns "h" i)).get!.type.getAppArgs
      let mut p := no
      for (y, l') in (elems a[2]!).reverse do
        let .const (.str _ y') _ := y | throwError "part {i}"
        p := mkApp4 al y l' P[(y'.drop 1).toString.toNat!]! p
      P := P.set! i (mkApp5 st a[0]! a[1]! a[2]! (mkConst (nm ns "h" i)) p)
    -- the statement: below `In`, the step and `k` open boxes `In` is the variable `k + 1`
    let mut T := Expr.app (mkBVar (m + 1)) (mkConst (nm ns "b" r)); let mut V := P[r]!
    for j in [0:m] do
      let k := m - 1 - j; let A := Expr.app (mkBVar (k + 1)) (mkConst (nm ns "b" opens[k]!))
      T := .forallE `h A T .default; V := .lam `h A V .default
    let S := mkApp2 (mkConst ``Step) Pt (mkBVar 0); let I := Expr.forallE `y nat (.sort .zero) .default
    T := .forallE `In I (.forallE `st S T .default) .default; V := .lam `In I (.lam `st S V .default) .default
    liftCoreM <| addDecl <| .thmDecl { name := nm ns "z" r, levelParams := [], type := T, value := V }

/-- the numeral of a declared box -/
def boxNum (env : Environment) (b : Expr) : CommandElabM Nat := do
  let .const n _ := b | throwError "a box that is not declared"
  let some (.defnInfo d) := env.find? n | throwError "{n}"
  match d.value.nat? with
  | some k => return k
  | none => match d.value with
    | .lit (.natVal k) => return k
    | _ => throwError "{n} is not a numeral"

elab "pack_tree " s:str D:ident t:str : command => do
  let ns ← getCurrNamespace; let env ← getEnv; let In := mkConst (ns ++ `In); let pt := mkConst (ns ++ `pt)
  let names := (t.getString.splitOn " ").filter (!·.isEmpty)
  -- the beginnings of the packets: number of the box, theorem, open boxes
  let mut beg : Std.HashMap Nat (Name × Expr × Array Expr) := {}; let mut order : Array Nat := #[]
  for p in names do
    let q := D.getId ++ p.toName; let mut i := 0; let mut any := false
    while env.contains (nm q "b" i) do
      if let some z := env.find? (nm q "z" i) then
        let mut T := z.type.bindingBody!.bindingBody!; let mut L := #[]
        while T.isForall do
          L := L.push T.bindingDomain!.appArg!
          T := T.bindingBody!
        let k ← boxNum env T.appArg!
        if beg.contains k then throwError "{q}: a box begins twice"
        beg := beg.insert k (nm q "z" i, T.appArg!, L); order := order.push k; any := true
      i := i + 1
    unless any do throwError "{q} has no beginning"
  -- the packets in an order in which the open boxes come first
  let mut proof : Std.HashMap Nat Expr := {}; let mut stack := [order[0]!]; let mut busy : Std.HashSet Nat := {}; let mut c := 0
  while !stack.isEmpty do
    let k := stack.head!
    if proof.contains k then stack := stack.tail!; continue
    let some (z, b, L) := beg[k]? | throwError "an open box is not the beginning of a packet"
    let mut args := #[]; let mut wait := []
    for y in L do
      let j ← boxNum env y
      match proof[j]? with
      | some p => args := args.push p
      | none => wait := j :: wait
    if wait.isEmpty then
      let n := nm ns "y" c; c := c + 1
      liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type := .app In b, value := mkAppN (mkApp2 (mkConst z) In pt) args }
      proof := proof.insert k (mkConst n); stack := stack.tail!
    else
      if busy.contains k then
        for j in wait do unless beg.contains j do throwError "{z}: an open box is not the beginning of a packet"
        throwError "{z}: the packets go in a circle"
      busy := busy.insert k; stack := wait ++ stack
  unless proof.size == beg.size do throwError "{beg.size - proof.size} beginnings of packets are not used"
  let k0 := order[0]!
  liftCoreM <| addDecl <| .thmDecl { name := ns ++ s.getString.toName, levelParams := [], type := .app In (beg[k0]!).2.1, value := proof[k0]! }

end Tammes.CertK.Pack.Text
