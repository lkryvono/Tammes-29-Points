import Tammes.OctJointK

/-! # Kernel check of the cut JOINT for a triangulation with a vertex of degree 3 (worker E)

`cutT K`: the test `K` (ANGLE and JOINT, Tammes/OctJointK.lean) and, for a cut JOINT, no ring and no amount for the star of a vertex of degree 3.
Kernel file: definitions only. Soundness: Tammes/OctJoint3.lean. Written by work/e/o29/oct/mkt3.py. -/

noncomputable section
namespace Tammes.Big.C.L32.O.J
open Tammes.Big.C.Jn (ya)
/-- no ring, and the amount 0 for every vertex of degree 1 to 3 -/
def lone3 (S YS r : Nat) : Bool := an (Nat.beq r 0) (an (Nat.beq (ya YS 0) 0) (force (nn S) fun n => all n fun i => force (dg S (Nat.add i 1)) fun d => oor (Nat.blt 3 d) (oor (Nat.beq d 0) (Nat.beq (ya YS (Nat.add i 1)) 0))))
def lone (d : List Nat) (S : Nat) : Bool :=
  pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun _ d => pop d fun YS d => pop d fun r _ => lone3 S YS r
def cutT (K : List Nat → Nat → Bool) (d : List Nat) (w : Nat) : Bool := an (pop d fun k e => force k fun k => ite (Nat.blt k 3) true (force (Nat.shiftRight w 3) fun S => lone e S)) (K d w)
end Tammes.Big.C.L32.O.J
