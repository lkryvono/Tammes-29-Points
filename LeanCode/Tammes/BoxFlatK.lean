module

public import Tammes.FaceBoxK

/-! # Leaves of box trees as one number, the kernel part (worker E), Init only

A tree of `Tammes/FaceBoxK.lean` may be any closed term of the type `Tr`; the theorems on trees do not care how it is written. Here a leaf is written as ONE number that the kernel takes apart
when it reads the leaf: multipliers 24 bits, edges 64 bits, bounds of the faces 48 bits, in the order of the fields. A compiled leaf takes about .5 KB instead of 4 KB. -/

@[expose] public noncomputable section
namespace Tammes.BoxK
open FaceK (force)

/-- `k` fields of `w` bits, `M = 2 ^ w - 1` -/
def unp (w M k : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih x => force (Nat.land x M) fun a => force (Nat.shiftRight x w) fun y => List.cons a (ih y)) k
/-- lists with `n + e` fields of `w` bits for every `n` of the list `l` -/
def unpL (w M e : Nat) (l : List Nat) : Nat → List (List Nat) :=
  List.rec (motive := fun _ => Nat → List (List Nat)) (fun _ => []) (fun n _ ih x => List.cons (unp w M (Nat.add n e) x) (force (Nat.shiftRight x (Nat.mul w (Nat.add n e))) ih)) l
def um (k x : Nat) : List Nat := unp 24 16777215 k x
def ue (k x : Nat) : List Nat := unp 64 18446744073709551615 k x
def ub (k x : Nat) : List Nat := unp 48 281474976710655 k x
/-- a leaf of a star -/
def fS (d x : Nat) : Ls := ⟨Nat.land x 16777215, ue d (Nat.shiftRight x 24), ub d (Nat.shiftRight x (Nat.add 24 (Nat.mul 64 d)))⟩
/-- a leaf of a star with its second ring: `x` the multipliers, `y` the edges, `z` the bounds -/
def fR (w : List Nat) (d x y z : Nat) : Lr :=
  ⟨Nat.land x 16777215, um d (Nat.shiftRight x 24), ue d y, ue d (Nat.shiftRight y (Nat.mul 64 d)), unpL 64 18446744073709551615 1 w (Nat.shiftRight y (Nat.mul 128 d)),
    ub d z, ub d (Nat.shiftRight z (Nat.mul 48 d)), unpL 48 281474976710655 0 w (Nat.shiftRight z (Nat.mul 96 d))⟩
/-- a node: `x = p + 1024 c` -/
def fN {α : Type} (x : Nat) (a b : Tr α) : Tr α := .nd (Nat.land x 1023) (Nat.shiftRight x 10) a b
end Tammes.BoxK
