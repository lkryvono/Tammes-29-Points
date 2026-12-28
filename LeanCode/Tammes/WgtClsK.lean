module

public import Tammes.StarClsK
public import Tammes.WgtK

/-! # Prices of weighted stars for one class of degrees, the kernel part (worker B), Init only

`Wg`: the weights by the codes `degree - 4`: `o` across the rim edge `x y` of a star of degree `d` (place `16 d + 4 x + y`), `f` for the other faces at the ring vertex `x` (place `4 d + x`), `u` twice
the transfer between the corners of a face plus `2^40`; `R0..R3` the prices of the words by the number `cod`. `Wo`: one word with the weight `al` of the faces at the centre, the weights `be`, `ga`, and
the price `s`. `woOK`: the weights of the faces around every corner of the star add up to at most `K`. `wcls`: all words of a class. -/

@[expose] public noncomputable section
namespace Tammes.WgtK
open FaceK (force and2 all)
open StarK (nth lng sumL cnt f64 f40 fw cod oz sp app orT num5 num5r words pick tot Vl Rw covLL)
set_option linter.unusedVariables false

structure Wg where
  (K o f u R0 R1 R2 R3 : Nat)
def Wg.V (G : Wg) : Vl := ⟨0, 0, G.R0, G.R1, G.R2, G.R3⟩
structure Wo where
  (w : List Nat) (al s : Nat) (be ga : List Nat)
def go (G : Wg) (d a b : Nat) : Nat := f64 G.o (Nat.add (Nat.mul 16 d) (Nat.add (Nat.mul 4 a) b))
def gf (G : Wg) (d a : Nat) : Nat := f64 G.f (Nat.add (Nat.mul 4 d) a)
def gu (G : Wg) (d a b : Nat) : Nat := f64 G.u (Nat.add (Nat.mul 16 d) (Nat.add (Nat.mul 4 a) b))
/-- the tables are symmetric, the transfers of the three corners of a face have the sum 0 -/
def Wg.ok (G : Wg) : Bool := all 4 fun a => all 4 fun b => all 4 fun c =>
  and2 (Nat.beq (go G a b c) (go G a c b)) (Nat.beq (Nat.add (gu G a b c) (Nat.add (gu G b c a) (gu G c a b))) 3298534883328)
/-- the corner between the neighbours `i` and `i + 1` of a star of degree `D` with the word `w`; `S` the sum of all `gf` at the centre -/
def corner (G : Wg) (d D al S : Nat) (w : List Nat) (i : Nat) : Bool :=
  force (nth w (Nat.mod (Nat.add i (Nat.sub D 1)) D)) fun p => force (nth w i) fun a => force (nth w (Nat.mod (Nat.add i 1) D)) fun b => force (nth w (Nat.mod (Nat.add i 2) D)) fun r =>
  Nat.ble (Nat.add (Nat.add (Nat.mul 2 (Nat.add al S)) oz) (Nat.add (go G p d a) (go G r d b)))
    (Nat.add (Nat.add (Nat.mul 2 G.K) (gu G d a b)) (Nat.mul 2 (Nat.add (Nat.add (gf G p d) (gf G a d)) (Nat.add (gf G b d) (gf G r d)))))
def corners (G : Wg) (d al : Nat) (w : List Nat) : Bool :=
  force (Nat.add d 4) fun D => force (cnt (fun x => gf G x d) w) fun S => all D fun i => corner G d D al S w i
def woOK (G : Wg) (d : Nat) (r : Wo) : Bool :=
  and2 (Nat.beq (lng r.w) (Nat.add d 4)) (and2 (all (Nat.add d 4) fun i => force (nth r.w i) fun a => force (nth r.w (Nat.mod (Nat.add i 1) (Nat.add d 4))) fun b =>
    and2 (Nat.beq (nth r.be i) (go G d a b)) (Nat.beq (nth r.ga i) (gf G d a))) (and2 (corners G d r.al r.w) (corners G d r.al r.w.reverse)))

/-! ### Every word has a row -/
def toRw (r : Wo) : Rw := ⟨r.w, 0, [], [], [], [], [], [], [], r.s⟩
/-- the word with the number `c` has at least `D - 1` neighbours of degree 4 -/
def zeros (D c : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih c => Nat.add (Nat.rec (motive := fun _ => Nat) 1 (fun _ _ => 0) (Nat.mod c 4)) (ih (Nat.div c 4))) D c
/-- every word without mark has too many neighbours of degree 4, or its star alone costs more than the budget `B` (table `T0`) -/
def rest (T0 B D q m : Nat) : Bool := all q fun i => all 4 fun j => force (Nat.add (Nat.mul 4 i) j) fun c =>
  Bool.rec (motive := fun _ => Bool) (orT (Nat.blt B (f40 T0 c)) (Nat.ble D (Nat.succ (zeros D c)))) true (Nat.testBit m c)
def covW (T0 B T q D : Nat) (l : List (List Wo)) : Bool := covLL T q D (l.map fun l => l.map toRw) 0 (rest T0 B D q)

/-- a word that does not occur: with the weight 256 for all faces its price is larger than 256 times the budget `B` -/
def impOK (B : Nat) (r : Wo) : Bool :=
  and2 (Nat.blt (Nat.mul 256 B) r.s) (and2 (Nat.beq r.al 256) (all (lng r.w) fun i => and2 (Nat.beq (nth r.be i) 256) (Nat.beq (nth r.ga i) 256)))
/-- the cost of a face is not negative -/
def posOK (W : Wp) (L : List BoxK.Bb) : Bool := and2 (Nat.ble W.b 1099511627776) (and2 (Nat.blt W.q 65536)
  (force (Nat.mul 2 W.S) fun a => force (Nat.mul 65536 W.q) fun E => BoxK.fc L 12582912 12582912 12582912 a E a E a E (Nat.sub 1099511627776 W.b)))

/-! ### One class -/
/-- the transfers `w` between the corners of a face plus `2^40`, the factor `lam`, the divisor `Z`, the smallest values of the degrees (negative and positive part) -/
structure Wc where
  (w lam Z P N : Nat)
def Wc.sym (C : Wc) : Bool := all 4 fun a => all 4 fun b => all 4 fun c =>
  let t (a b c : Nat) := f64 C.w (Nat.add (Nat.mul 16 a) (Nat.add (Nat.mul 4 b) c))
  Nat.beq (Nat.add (t a b c) (Nat.add (t b c a) (t c a b))) 3298534883328
/-- the sum over the pairs of neighbours around the word -/
def cyc (f : Nat → Nat → Nat) (w : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a l _ => sp f (app l [a]) a) w
def wleaf (G : Wg) (V0 : Vl) (B : Nat) (C : Wc) (e : Nat → Nat) (d D : Nat) (w : List Nat) : Bool :=
  orT (Nat.ble D (Nat.succ (cnt (fun x => Nat.rec (motive := fun _ => Nat) 1 (fun _ _ => 0) x) w))) (force (cod w) fun c => orT (Nat.blt B (f40 (V0.R d) c))
    (force (Nat.add (Nat.mul C.lam (Nat.add (f40 (G.V.R d) c) (cyc (fun a b => f64 C.w (Nat.add (Nat.mul 16 d) (Nat.add (Nat.mul 4 a) b))) w))) (fw C.N d)) fun p =>
     force (Nat.add (Nat.mul C.lam (Nat.mul D oz)) (fw C.P d)) fun n =>
      and2 (Nat.ble (Nat.add n (Nat.mul C.Z (e (num5 w 0)))) p) (Nat.ble (Nat.add n (Nat.mul C.Z (e (num5r w)))) p)))
def wcls (G : Wg) (V0 : Vl) (B : Nat) (C : Wc) (e : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Bool :=
  pick fun d => words (wleaf G V0 B C (e (Nat.add d 4)) d (Nat.add d 4)) (Nat.add d 4) []
/-- the prices are at most `m` together; `B` the budget of the cost with the weight 1 -/
def Wc.fin (C : Wc) (K B m n0 n1 n2 n3 : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.mul C.lam (Nat.mul (Nat.mul 3 K) B)) (tot (fw C.N) n0 n1 n2 n3)) (Nat.add (Nat.mul C.Z (Nat.succ m)) (tot (fw C.P) n0 n1 n2 n3))
end Tammes.WgtK
