module

public import Tammes.WgtClsK

/-! # Prices of stars for one class of degrees from three prices together, the kernel part (worker B), Init only

One inequality for every word: the two ordinary prices of the class `C : Cl` (Tammes/StarClsK.lean) with the multipliers `M0`, `M1`, and the weighted price of the table `G` with the transfers and the
factor of `W : Wc` (Tammes/WgtClsK.lean). The divisor `Z` and the smallest values `P`, `N` of the degrees are those of `C`; `Z`, `P`, `N` of `W` are not used. -/

@[expose] public noncomputable section
namespace Tammes.JoinK
open FaceK (force and2 all)
open StarK (cnt f40 f64 fw cod oz orT num5 num5r words pick tot Vl Cl imp nth3 comp)
open WgtK (Wg Wc cyc)
set_option linter.unusedVariables false

/-- the inequality of a word; a word with a number in the table `U` does not occur -/
def leaf (C : Cl) (G : Wg) (U : Vl) (W : Wc) (e : Nat → Nat) (d D : Nat) (w : List Nat) : Bool :=
  orT (Nat.ble D (Nat.succ (cnt (fun x => Nat.rec (motive := fun _ => Nat) 1 (fun _ _ => 0) x) w)))
    (force (cod w) fun c => orT (Nat.blt 0 (f40 (U.R d) c)) (force (f40 (C.V0.R d) c) fun r0 => orT (imp C.V0 C.M0.B C.t0 d r0 w) (force (f40 (C.V1.R d) c) fun r1 => orT (imp C.V1 C.M1.B C.t1 d r1 w)
      (nth3 w fun a b k l => comp C.V0 C.M0 d D a b k l w r0 0 0 fun p n => comp C.V1 C.M1 d D a b k l w r1 p n fun p n =>
        force (Nat.add (Nat.add p (Nat.mul W.lam (Nat.add (f40 (G.V.R d) c) (cyc (fun a b => f64 W.w (Nat.add (Nat.mul 16 d) (Nat.add (Nat.mul 4 a) b))) w)))) (fw C.N d)) fun p =>
        force (Nat.add (Nat.add n (Nat.mul W.lam (Nat.mul D oz))) (fw C.P d)) fun n =>
        and2 (Nat.ble (Nat.add n (Nat.mul C.Z (e (num5 w 0)))) p) (Nat.ble (Nat.add n (Nat.mul C.Z (e (num5r w)))) p)))))
def cls (C : Cl) (G : Wg) (U : Vl) (W : Wc) (e : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Bool :=
  pick fun d => words (leaf C G U W (e (Nat.add d 4)) d (Nat.add d 4)) (Nat.add d 4) []
/-- the prices are at most `m` together; `B` the budget of the cost of the weighted stars -/
def fin (C : Cl) (W : Wc) (K B m n0 n1 n2 n3 : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.add (Nat.add (Nat.mul C.M0.lam (Nat.mul (Nat.mul 3 C.M0.K) C.M0.B)) (Nat.mul C.M1.lam (Nat.mul (Nat.mul 3 C.M1.K) C.M1.B))) (Nat.mul W.lam (Nat.mul (Nat.mul 3 K) B))) (tot (fw C.N) n0 n1 n2 n3))
    (Nat.add (Nat.mul C.Z (Nat.succ m)) (tot (fw C.P) n0 n1 n2 n3))
/-- everything of a class except the words -/
def ok (C : Cl) (G : Wg) (W : Wc) (P0 P1 P2 : StarK.Pm) (N B m n0 n1 n2 n3 : Nat) : Bool :=
  and2 (and2 (C.M0.ok) (and2 (C.M1.ok) W.sym)) (and2 (and2 (StarK.bud P0 N n0 n1 C.M0.B) (and2 (StarK.bud P1 N n0 n1 C.M1.B) (StarK.bud P2 N n0 n1 B)))
    (and2 (and2 (Nat.beq C.t0 (tot (f64 C.V0.L) n0 n1 n2 n3)) (Nat.beq C.t1 (tot (f64 C.V1.L) n0 n1 n2 n3))) (fin C W G.K B m n0 n1 n2 n3)))
end Tammes.JoinK
