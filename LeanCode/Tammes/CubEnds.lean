import Tammes.CubGoText

/-! # Trees of cubic passes with divisions that end in boxes of a given kind (worker D)

`Ends M C Lo Hi`: every set of products with the angle sums of the map `M` in the box `Lo, Hi` lies in a box that passes the test `C`. Steps: a pass (`Ends.go`), a division (`Ends.cut`), a contradiction (`Ends.void`),
an end (`Ends.fin`). `near_of_ends`: if the test is `endC` (the box lies in the neighbourhood of the reference), every configuration in the first box is near the reference. This is `near_of_go` of `Tammes/CubGo.lean`
with divisions. All statements are for any number of points. -/
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub
open CertK.Row Finset CertK Gen Hull27
open scoped RealInnerProductSpace

/-- every set of products with the angle sums in the box `Lo, Hi` lies in a box that passes the test `C` -/
def Ends (M : Map) (C : ℕ → ℕ → Bool) (Lo Hi : ℕ) : Prop := ∀ x : ℕ → ℝ, AngS M.nv M.fs x → InB M.h M.fs Lo Hi x → ∃ a b, C a b = true ∧ InB M.h M.fs a b x

/-- **A division of a box.** -/
theorem InB.cut {h : ℕ} {fs : List Fc} {Lo Hi : ℕ} (e c : ℕ) (he : e < h) (hc : c < 2 ^ 48) {x : ℕ → ℝ} (i : InB h fs Lo Hi x) : InB h fs Lo (cutH Hi e c) x ∨ InB h fs (cutL Lo e c) Hi x := by
  obtain ⟨l, u, bl, bu, X, hX, hx⟩ := i
  rcases le_total (X e) c with le | le
  · refine Or.inl ⟨l, _, bl, bx_cutH bu he, X, fun i hi => ⟨(hX i hi).1, ?_⟩, hx⟩
    split
    · next q => rw [q, Nat.cast_min]; exact le_min (hX e he).2 le
    · exact (hX i hi).2
  · refine Or.inr ⟨_, u, bx_cutL bl he hc, bu, X, fun i hi => ⟨?_, (hX i hi).2⟩, hx⟩
    split
    · next q => rw [q, Nat.cast_max]; exact max_le (hX e he).1 le
    · exact (hX i hi).1

theorem Ends.fin {M : Map} {C : ℕ → ℕ → Bool} (Lo Hi : ℕ) (k : C Lo Hi = true) : Ends M C Lo Hi := fun x _ i => ⟨Lo, Hi, k, i⟩
theorem Ends.void {M : Map} {C : ℕ → ℕ → Bool} {Lo Hi : ℕ} (v : Void M Lo Hi) : Ends M C Lo Hi := fun x a i => (v x a i).elim
theorem Ends.go {M : Map} {C : ℕ → ℕ → Bool} {Lo Hi Lo' Hi' : ℕ} (g : Go M Lo Hi Lo' Hi') (n : Ends M C Lo' Hi') : Ends M C Lo Hi := fun x a i => n x a (g x a i)
theorem Ends.cut {M : Map} {C : ℕ → ℕ → Bool} (Lo Hi e c Lo' Hi' : ℕ) (k : kCut Lo Hi M e c Lo' Hi' = true) (a : Ends M C Lo Hi') (b : Ends M C Lo' Hi) : Ends M C Lo Hi := fun x ax i => by
  obtain ⟨k1, k⟩ := nd_iff.mp k
  obtain ⟨k2, k⟩ := nd_iff.mp k
  obtain ⟨k3, k4⟩ := nd_iff.mp k
  obtain rfl := Nat.eq_of_beq_eq_true k3
  obtain rfl := Nat.eq_of_beq_eq_true k4
  rcases i.cut e c (Nat.le_of_ble_eq_true k1) (Nat.le_of_ble_eq_true k2) with i | i
  exacts [a x ax i, b x ax i]

variable {N : ℕ} [NeZero N]
/-- **From a box of the tree to the neighbourhood of the reference, by cubic passes and divisions.** `X`: the box, `Lo, Hi`: the first box of the passes. -/
theorem near_of_ends {M : Map} (hN : M.nv = N) (le : ∀ f ∈ M.fs, ∀ o < 3, f.e o < M.h) {es : List (ℕ × ℕ)} (E : Edg M.nv M.fs es) {cn cd ch cd' : ℕ} (h1 : cn < cd) (h1' : 0 < cd') {c0 c1 : ℝ}
    (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd') {t : List (Triple N)} (ht : tris N M.fs = t) {X Lo Hi : ℕ} (sL : Lo < 2 ^ (48 * M.h)) (sH : Hi < 2 ^ (48 * M.h))
    (box : (List.range M.h).all (fun e => Nat.ble (fe Lo e) (fe Hi e)) = true) (k : tkc cn cd ch cd' X Lo Hi M.fs = true)
    {M' : List (Triple N)} {E' : List (Fin N × Fin N)} {tp : Fin N → Fin N → ℤ} {dn dd : ℤ} {ρ : Fin N → Fin N} {C : ℕ → ℕ → Bool} (hC : ∀ a b, C a b = true → endC M.h M.fs es t M' E' tp dn dd ρ a b = true)
    (g : Ends M C Lo Hi) {pr : Fin N → Fin N → ℝ} (hp : ∀ i j, pr i j = (tp i j : ℝ) / 10 ^ 24) {del : ℝ} (hd : del = (dn : ℝ) / dd)
    (Y : Fin N → V) (σ : Equiv.Perm (Fin N)) (s : Sep c1 Y) (r : Rz c0 t X Y σ) : ∃ τ : Equiv.Perm (Fin N), Near E' M' pr del (Y ∘ τ) := by
  obtain ⟨a, b⟩ := enter_box hN le E h1 h1' hc hc' ht sL sH box k s r
  obtain ⟨u, v, l, i⟩ := g _ a b
  obtain rfl : pr = fun i j => (tp i j : ℝ) / 10 ^ 24 := funext fun i => funext fun j => hp i j
  rw [hd]
  exact near_of_box le (hC u v l) r i
end Tammes.Cub

/-! ## As text -/
namespace Tammes.Cub.Text
open Lean Elab Command Meta
/-- `p i` a pass (`cub_go`) and what follows, `x i` an exclusion (`cub_excl`), `c e` two ends of the edge `e` have changed places, `s e c` a division and then the two subtrees, `e i` the end of the pass `i`,
`t name` a part that is proved before -/
partial def buildE (c : String → Expr) (C : Expr) (pre : Name) : List String → Nat × Nat → CoreM (Expr × List String)
  | "p" :: i :: ts, (Lo, Hi) => do
    let n := pre ++ .mkSimple s!"s{i}"
    let (_, a, b, a', b') ← goOf n
    unless a == Lo && b == Hi do throwError "the pass {n} does not begin with this box"
    let (e, ts) ← buildE c C pre ts (a', b')
    return (mkAppN (mkConst ``Ends.go) #[c "M", C, nat Lo, nat Hi, nat a', nat b', mkConst n, e], ts)
  | "x" :: i :: ts, (Lo, Hi) => return (mkAppN (mkConst ``Ends.void) #[c "M", C, nat Lo, nat Hi, mkConst (pre ++ .mkSimple s!"s{i}")], ts)
  | "c" :: e :: ts, (Lo, Hi) => return (mkAppN (mkConst ``Ends.void) #[c "M", C, nat Lo, nat Hi, mkAppN (mkConst ``stp_cross) #[c "M", nat Lo, nat Hi, nat (e.toNat?.getD 0), yes]], ts)
  | "e" :: _ :: ts, (Lo, Hi) => return (mkAppN (mkConst ``Ends.fin) #[c "M", C, nat Lo, nat Hi, yes], ts)
  | "t" :: n :: ts, _ => return (mkConst (pre ++ .mkSimple n), ts)
  | "s" :: e :: k :: ts, (Lo, Hi) => do
    let e := e.toNat?.getD 0; let k := k.toNat?.getD 0
    let Lo' := Lo + ((k - fe' Lo e) <<< (48 * e)); let Hi' := Hi - ((fe' Hi e - k) <<< (48 * e))
    let (a, ts) ← buildE c C pre ts (Lo, Hi')
    let (b, ts) ← buildE c C pre ts (Lo', Hi)
    return (mkAppN (mkConst ``Ends.cut) #[c "M", C, nat Lo, nat Hi, nat e, nat k, nat Lo', nat Hi', yes, a, b], ts)
  | _, _ => throwError "cub_ends: shape"
/-- `cub_ends ns C pre nm "Lo Hi" "shape"`: the steps `pre.s0, pre.s1, ..` of a tree together, `nm : Ends ns.M ns.C Lo Hi` -/
elab "cub_ends " ns:ident C:ident pre:ident nm:ident b:str s:str : command => do
  let nm ← full nm.getId
  liftCoreM do
    let c (s : String) := mkConst (ns.getId ++ .mkSimple s)
    let [Lo, Hi] := nums b.getString | throwError "cub_ends: two numbers"
    let (e, ts) ← buildE c (mkConst C.getId) pre.getId ((s.getString.splitOn " ").filter (· ≠ "")) (Lo, Hi)
    unless ts.isEmpty do throwError "cub_ends: rest"
    thm nm (mkApp4 (mkConst ``Ends) (c "M") (mkConst C.getId) (nat Lo) (nat Hi)) e
end Tammes.Cub.Text
#print axioms Tammes.Cub.near_of_ends
