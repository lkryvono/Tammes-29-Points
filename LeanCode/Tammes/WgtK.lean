module

public import Tammes.FaceBoxK

/-! # Box trees for stars whose faces have weights, the kernel part (worker B), Init only

A face with the weight `ω` costs `ω` times the cost with the constants `S, q, b` of `Wp`. The rows are those of `BoxK.ringOK`: `al` is the weight at the centre, `be i` that of the face across the
rim edge `i`, `ga i` that of the other faces at the neighbour `i`. The quadratic coefficient of an edge is stored for the side with the smaller weight; the other side has `q` times the difference
of the weights more (`up`). -/

@[expose] public noncomputable section
namespace Tammes.WgtK
open FaceK (force and2 all)
open StarK (Pm fE rv nth nthL sumL lng sumLL score z0)
open BoxK (Bb Lr Tr trOK full fld fc f2 f4)
set_option linter.unusedVariables false

/-- the constants for the weight 1 -/
structure Wp where
  (S b q : Nat)
/-- no payments of corners -/
def Pz : Pm := ⟨[], 0, 0, 0, 0, 0⟩
/-- `2 S ω - μ - ν` if this is a natural number; the multipliers are stored plus `2^20` -/
def wt (W : Wp) (om x y : Nat) (f : Nat → Bool) : Bool := force (Nat.add x y) fun t => force (Nat.add (Nat.mul 2 (Nat.mul W.S om)) 2097152) fun G =>
  Bool.rec (motive := fun _ => Bool) false (force (Nat.sub G t) f) (Nat.ble t G)
/-- the edge `E` at the side of a face of weight `x` with a face of weight `y` on the other side -/
def up (W : Wp) (E x y : Nat) (f : Nat → Bool) : Bool := force (Nat.mul W.q (Nat.sub x y)) fun d =>
  and2 (Nat.blt (Nat.add (fE E 16) d) 65536) (force (Nat.add E (Nat.mul 65536 d)) f)
/-- `a` for the first, `b` for the other numbers -/
def sel (n a b : Nat) : Nat := Nat.rec (motive := fun _ => Nat) a (fun _ _ => b) n
def ringFace (W : Wp) (L : List Bb) (w be ga : List Nat) (al : Nat) (r : Lr) (Z d i : Nat) : Bool :=
  force (Nat.mod (Nat.add i 1) d) fun j => force (nth w i) fun n => force (nth r.m i) fun x => force (nth r.m j) fun y =>
  force (nth be i) fun bi => force (nth be (Nat.mod (Nat.add i (Nat.sub d 1)) d)) fun bp => force (nth ga i) fun gi =>
  force (sel (nth w j) (nth be j) (nth ga j)) fun gj => force (sel n bp gi) fun gl =>
  wt W al r.m0 x fun a0 => wt W al x y fun a1 => wt W al r.m0 y fun a2 => wt W bi x y fun b1 => wt W bi x z0 fun bx => wt W bi y z0 fun bY => wt W (sel n bi gi) x z0 fun ax => wt W gi z0 z0 fun o =>
  force (Nat.mul 16 i) fun k => force (Nat.mul 16 j) fun l => force (fld Z (Nat.add k 1)) fun iZ =>
  force (nth r.W i) fun A => force (nth r.Z i) fun B => force (rv (nth r.W j)) fun C => force (nth r.MC i) fun M =>
  and2 (force (fld Z k) fun i0 => force (fld Z l) fun i2 => up W B al bi fun B => fc L i0 iZ i2 a0 A a1 B a2 C M)
  (and2 (force (rv B) fun B => force (nth (nthL r.U i) n) fun A => force (rv (nth (nthL r.U j) 0)) fun C => force (nth r.MO i) fun M =>
    force (fld Z (Nat.add k (Nat.add 2 n))) fun i1 => force (fld Z (Nat.add l 2)) fun i2 =>
      up W B bi al fun B => up W A bi gl fun A => up W C bi gj fun C => f2 Pz L iZ i1 i2 b1 B bx A bY C M)
  (and2 (Nat.beq (lng (nthL r.MF i)) n)
    (force (Nat.mul W.q gi) fun Q => and2 (Nat.blt Q 65536) (force (Nat.mul 65536 Q) fun D =>
    all n fun h => force (nth (nthL r.U i) h) fun A => force (rv (nth (nthL r.U i) (Nat.add h 1))) fun B => force (nth (nthL r.MF i) h) fun M =>
      force (fld Z (Nat.add k (Nat.add 2 h))) fun i0 => force (fld Z (Nat.add k (Nat.add 9 h))) fun i1 => force (fld Z (Nat.add k (Nat.add 3 h))) fun i2 =>
      up W A gi (sel h bp gi) fun A => up W B gi (sel (Nat.sub n (Nat.add h 1)) bi gi) fun B => f4 Pz L i0 i1 i2 ax A o D ax B M))))
/-- the sum of the weights of all faces -/
def wsum (al d : Nat) (w be ga : List Nat) : Nat :=
  Nat.add (Nat.mul d al) (Nat.add (sumL be) (List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun n _ ih l => Nat.add (Nat.mul n (nth l 0)) (ih (l.drop 1))) w ga))
def lrOK (W : Wp) (L : List Bb) (w be ga : List Nat) (al s : Nat) (r : Lr) (Z : Nat) : Bool :=
  force (lng w) fun d =>
  and2 (and2 (Nat.ble 4 d) (and2 (Nat.beq (lng r.m) d) (and2 (Nat.beq (lng r.MC) d) (and2 (Nat.beq (lng r.MO) d) (Nat.beq (List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) r.MF) d)))))
  (and2 (all d fun i => ringFace W L w be ga al r Z d i)
    (score Pz (Nat.add s (Nat.mul W.b (wsum al d w be ga))) (Nat.add r.m0 (sumL r.m)) (Nat.add d 1) (Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF)) (Nat.add (Nat.mul 2 d) (sumL w)) 0 0))
/-- the price `s` of a star with its second ring, `w` the degrees of the neighbours minus 4, with the weights `al`, `be`, `ga` of the faces -/
def ringOK (W : Wp) (L : List Bb) (w be ga : List Nat) (al s : Nat) (t : Tr Lr) : Bool :=
  and2 (and2 (Nat.beq (lng be) (lng w)) (Nat.beq (lng ga) (lng w))) (and2 (all (lng w) fun i => Nat.ble (nth w i) 6) (force (full (Nat.mul 16 (lng w))) (trOK (lrOK W L w be ga al s) t)))

/-- a tree in parts, see `BoxK.nd_ok` -/
theorem ring_of {W : Wp} {L : List Bb} {w be ga : List Nat} {al s : Nat} {t : Tr Lr} (g : and2 (Nat.beq (lng be) (lng w)) (Nat.beq (lng ga) (lng w)) = true)
    (h : all (lng w) (fun i => Nat.ble (nth w i) 6) = true) (k : force (full (Nat.mul 16 (lng w))) (trOK (lrOK W L w be ga al s) t) = true) : ringOK W L w be ga al s t = true := by
  show and2 _ (and2 _ _) = true
  rw [g, h, k]; rfl

end Tammes.WgtK
