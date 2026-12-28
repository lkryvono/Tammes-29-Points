import Tammes.CubText
import Tammes.CubGo

/-! # Cubic passes as steps from box to box, as text (worker D)

- `cub_go ns nd nm "Lo Hi R1 .. Rk"`: the same text and the same evaluation as `cub_pass`; result `nm : Go M Lo Hi Lo' Hi'`.
- `cub_chain pre nm i j`: the steps `pre.s<i>, .., pre.s<j>` joined; result `nm : Go M Lo Hi Lo' Hi'`. -/
namespace Tammes.Cub.Text
open Lean Elab Command Meta

elab "cub_go " ns:ident nd:ident nm:ident s:str : command => do
  let nd ← full nd.getId; let nm ← full nm.getId
  liftCoreM do match nums s.getString with
  | Lo :: Hi :: rs =>
    let c (s : String) := mkConst (ns.getId ++ .mkSimple s)
    let G := acc' rs; let h ← value (mkApp (mkConst ``Map.h) (c "M"))
    let Lo' := Lo + G % 2 ^ (48 * h); let Hi' := Hi - (G >>> (48 * h))
    thm nm (mkAppN (mkConst ``Go) #[c "M", nat Lo, nat Hi, nat Lo', nat Hi'])
      (mkAppN (mkConst ``stp_go) #[c "M", c "ok", c "tb", mkConst (nd ++ `an), mkConst (nd ++ `anc), mkConst (nd ++ `t), mkConst (nd ++ `pf), nat Lo, nat Hi, natL rs, nat Lo', nat Hi', yes])
  | _ => throwError "cub_go"

/-- the four numbers of a statement `Go M Lo Hi Lo' Hi'` -/
def goOf (n : Name) : CoreM (Expr × Nat × Nat × Nat × Nat) := do
  let some ci := (← getEnv).find? n | throwError "no step {n}"
  match ci.type.getAppArgs with
  | #[M, .lit (.natVal a), .lit (.natVal b), .lit (.natVal c), .lit (.natVal d)] => return (M, a, b, c, d)
  | _ => throwError "no step {n}"
elab "cub_chain " pre:ident nm:ident i:num j:num : command => do
  let nm ← full nm.getId; let st (k : Nat) := pre.getId ++ .mkSimple s!"s{k}"
  liftCoreM do
    let (M, a, b, c, d) ← goOf (st i.getNat)
    let mut e := mkConst (st i.getNat); let mut c := c; let mut d := d
    for k in [i.getNat + 1 : j.getNat + 1] do
      let (_, c0, d0, c', d') ← goOf (st k)
      unless c0 == c && d0 == d do throwError "the step {k} does not begin where the step before ends"
      e := mkAppN (mkConst ``Go.trans) #[M, nat a, nat b, nat c, nat d, nat c', nat d', e, mkConst (st k)]
      c := c'; d := d'
    thm nm (mkAppN (mkConst ``Go) #[M, nat a, nat b, nat c, nat d]) e
end Tammes.Cub.Text
