import Tammes.SlimAK
import Tammes.BigJoint8HK

/-! # The checks from a vertex of degree 8 with all known faces at once (worker E), Init only

`facesT` is `faces` of Tammes/SlimK.lean (worker A) with the table of the vertices as an argument; the star of the vertex of degree 8 with its second ring is one more ring, with the labels 1 to 9. A ring
of the table has a centre of degree at most 7 (a byte of the state has no room for more), so its bits are added as a constant. `joint8hS`: the statement of `joint8h` of Tammes/BigJoint8HK.lean.
Written by work/e/o29/slim/mk1.py. Soundness: Tammes/SlimHubOk.lean. -/

noncomputable section
namespace Tammes.Big.C.Sl
open Tammes.StarK (Vl f64 f40)
open Jn (Jc ya rng rngOK jok jvb jub rpr rlm hubK HM no1)
/-- the bit 46 of the lanes 1 to 9 of 64 bits -/
def HV : Nat := 17404329748619824290803916958516677318447642655174826498850344584361986008227571618017146411190776385423674992557831115834559486574744642389807112549054247714652059513206311971223215538176
/-- `faces` with the table `VT` of the vertices as an argument; `k` gets the numbers of the known faces at the vertices, and the sum of the bounds -/
def facesT (g : Nat) (J : Jc) (C : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (Q : Ct) (S FL0 nf EN0 CC VT r RR K : Nat) (k : Nat → Nat → Bool) : Bool :=
  an (Nat.ble nf 80) <|
  force (Nat.shiftRight (Nat.add nf 3) 2) fun nc => force (Nat.sub (Nat.mul 4 nc) nf) fun du => force (Nat.mod FL0 (pw (Nat.mul 58 nf))) fun FL =>
  loop1 (Nat.mul 50 g) S FL nc fun T0 M => force (Nat.sub T0 (Nat.mul 3 du)) fun T =>
  force (tr Q T) fun Tt => force (Nat.land T Tt) fun B => force (Nat.mul B 127) fun B7 =>
  force (Nat.land (Nat.mul (Nat.land B Q.ut) Q.ob) (Nat.land B7 (Nat.mul Q.ut 127))) fun R0 => force (Nat.lor R0 (tr Q R0)) fun RK =>
  force (Nat.lor CC (Nat.shiftLeft (Nat.lor (Nat.land EN0 Q.r107) Q.r1) 117)) fun EN =>
  an (Nat.beq (Nat.land S 248) 0) <| an (Nat.blt CC 1208925819614629174706176) <|
  an (Nat.beq (Nat.land T (Nat.mul Q.ob 254)) 0) <| an (Nat.beq (Nat.land (Nat.add RK (Nat.mul Q.ob 127)) (Nat.mul Q.ob 128)) (Nat.mul B 128)) <|
  loop2 (Nat.mul 50 g) S FL nc RK EN VT fun E0 E1 E2 X Y Z => simd g J C nc nf r RR K M E0 E1 E2 X Y Z
    (k (Nat.mod T 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Nat.mod M (Nat.sub (pw (Nat.mul 50 g)) 1)))
/-- **The check JOINT from a vertex of degree 8**, the arguments of `Jn.joint8h`, all known faces at once -/
def joint8hS (g : Nat) (C : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (Q : Ct) (V : Vl) (J : Jc) (G : Gr) (RH WH N S nf FL R EN WL UL ET s LN CC H m YS r RR : Nat) : Bool :=
  force (nn S) fun n => an (Nat.ble r 7) <| an (hubK S n WH) <| an (all r fun i => an (rngOK S n RR i) (rng S RR i fun _ x L => no1 (List.cons x L))) <|
  an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <| an (Nat.ble m 65535) <| an (Nat.beq (Nat.shiftRight RR (Nat.mul 32 r)) 0) <|
  force (Nat.shiftLeft G.one 47) fun hi => force (Nat.add (Nat.mul HM (ya YS 0)) (rlm S RR r)) fun RL => force (Nat.mul 3 m) fun K =>
  facesT g J C Q S FL nf EN CC (Nat.add (vtab Q S WL YS r RR) (Nat.shiftLeft HV r)) (Nat.add r 1) (Nat.add RR (Nat.shiftLeft (Nat.mul 1024 (ya YS 0)) (Nat.mul 32 r))) K fun c sM =>
  an (out G hi (Nat.add G.a.AL G.b.AL) (Nat.add G.b.AL G.c.AL) (Nat.add G.c.AL G.a.AL) LN s CC H) <|
  an (oor (Nat.ble N n) (four fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (an (Nat.blt 0 n) (an (Nat.blt 0 (dg S 1)) (Nat.beq (bt c 1) 8))) <|
  an (all n fun i => oor (Nat.beq i 0) (an (vok G S c WL LN s (Nat.add i 1)) (jok S c YS RL m (Nat.add i 1)))) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u => force (Nat.mul J.o J.S) fun S0 =>
  Nat.blt
    (Nat.add (Nat.mul J.o (Nat.add sM (Nat.mul nf (Nat.mul J.b K)))) (Nat.add (Nat.mul K J.B)
      (Nat.add (Nat.mul S0 (Nat.add (Nat.mul H Rr) (Nat.add (sm4 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655)) (tp (sm n fun i => wt WL (Nat.add i 1))))))
        (Nat.add (sm n fun i => jvb V S0 S c WL ET YS (Nat.add i 1)) (Nat.add (Nat.mul u (jub V S0 S UL ET m)) (Nat.mul (ya YS 1) (f64 V.L (Nat.sub (dg S 1) 4))))))))
    (Nat.add (Nat.mul J.o (Nat.mul 70368744177664 nf)) (Nat.add
      (Nat.mul S0 (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm4 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u))))) (Nat.add (Nat.mul (ya YS 1) (f64 V.L 4)) (Nat.add (Nat.mul (ya YS 0) RH) (rpr V S RR r)))))
end Tammes.Big.C.Sl
