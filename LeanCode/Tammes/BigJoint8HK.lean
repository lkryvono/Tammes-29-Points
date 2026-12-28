import Tammes.BigJoint8K

/-! # Kernel check of the cut JOINT with a price for the star of the vertex of degree 8 with its second ring (worker E)

`joint8h` is `joint8` of Tammes/BigJoint8K.lean (worker C) with one more ring: the label 1 with its neighbours 2 to 9. Its amount is the field 0 of `YS`, its price `RH` is a constant of the
root of the search, `WH` the code of the degrees of the neighbours. The star of the label 1 alone has a price too, the entry 4 of `V.L`. Written by work/e/h8/mk2.py. -/

noncomputable section
namespace Tammes.Big.C.Jn
open Tammes.StarK (Vl f64 f40)

/-- the neighbours of the vertex of degree 8 in the search that starts at it, in the order of `turn` -/
def L29 : List Nat := [2, 9, 8, 7, 6, 5, 4, 3]
/-- the label 1 with its neighbours 2 to 9 in this order, and the code of their degrees -/
def hubK (S n WH : Nat) : Bool :=
  an (Nat.ble 9 n) (an (all 8 fun i => an (Nat.blt 0 (dg S (Nat.add i 2))) (Nat.beq (th S 1 (Nat.add i 2)) (Nat.add 2 (Nat.mod (Nat.add i 7) 8)))) (Nat.beq (codL S L29) WH))
/-- the lanes of the labels 1 to 9, the field 7 -/
def HM : Nat := 5660721372412988031236521225922403931062964834850139423776631719285429500491388224750467340666735037261412410758400013866864750453482178543562250518782878357245304844350509798158222777102006512688211962318431695394832742739339395628931326315334094227568297653084711639581528229726488235808060433824904278928542785537287023102321178101628834841509361172686239284262823436047781465394336031312184420067761126666018404782726797060337148290976137253184173481275516316870479107922556016386412660070331517047068670650209505429864775024974115004208390194085298280328885230895104
/-- as `joint8`; in addition the star of the label 1 with its second ring, amount `ya YS 0`, price `RH` for the word with the code `WH`;
amount `ya YS 1` and price `V.L 4` for the star of the label 1 alone -/
def joint8h (V : Vl) (J : Jc) (RH WH : Nat) (G : Gr) (N S nf FL R EN WL UL ET s LN CC H m YS r RR : Nat) : Bool :=
  force (nn S) fun n => an (Nat.ble r 7) <| an (hubK S n WH) <| an (all r fun i => an (rngOK S n RR i) (rng S RR i fun _ x L => no1 (List.cons x L))) <| pas S FL 58 nf fun D c =>
  force (Nat.shiftLeft G.one 47) fun hi => force (Nat.add (Nat.mul HM (ya YS 0)) (rlm S RR r)) fun RL => force (Nat.mul 3 m) fun K =>
  force (sm R fun i => force (fd EN (Nat.mul 117 i) 166153499473114484112975882535043071) fun e => Nat.shiftLeft (Nat.land e 162259276829213363391578010288127) (Nat.mul 107 (Nat.shiftRight e 107))) fun EM =>
  an (all nf fun i => fa S FL 58 i fun x y z => jface J G hi D EM CC WL YS RL K (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) x y z) <|
  an (out G hi (Nat.add G.a.AL G.b.AL) (Nat.add G.b.AL G.c.AL) (Nat.add G.c.AL G.a.AL) LN s CC H) <|
  an (oor (Nat.ble N n) (four fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (an (Nat.blt 0 n) (an (Nat.blt 0 (dg S 1)) (Nat.beq (bt c 1) 8))) <|
  an (all n fun i => oor (Nat.beq i 0) (an (vok G S c WL LN s (Nat.add i 1)) (jok S c YS RL m (Nat.add i 1)))) <|
  an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u => force (Nat.mul J.o J.S) fun S0 =>
  Nat.blt
    (Nat.add (Nat.mul J.o (Nat.add (sm nf fun i => fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (Nat.mul nf (Nat.mul J.b K)))) (Nat.add (Nat.mul K J.B)
      (Nat.add (Nat.mul S0 (Nat.add (Nat.mul H Rr) (Nat.add (sm4 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655)) (tp (sm n fun i => wt WL (Nat.add i 1))))))
        (Nat.add (sm n fun i => jvb V S0 S c WL ET YS (Nat.add i 1)) (Nat.add (Nat.mul u (jub V S0 S UL ET m)) (Nat.mul (ya YS 1) (f64 V.L (Nat.sub (dg S 1) 4))))))))
    (Nat.add (Nat.mul J.o (Nat.mul 70368744177664 nf)) (Nat.add
      (Nat.mul S0 (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm4 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u))))) (Nat.add (Nat.mul (ya YS 1) (f64 V.L 4)) (Nat.add (Nat.mul (ya YS 0) RH) (rpr V S RR r)))))
end Tammes.Big.C.Jn

namespace Tammes.Big.C
open StarK (Vl)
open Jn (Jc)
/-- a JOINT cut without its kind; `k = 0`: grid `G`, otherwise `G'` -/
def cutJj8h (V : Vl) (J : Jc) (RH WH : Nat) (N : Nat) (G G' : Gr) (k : Nat) (d : List Nat) (S : Nat) : Bool :=
  pop d fun nf d => pop d fun FL d => pop d fun R d => pop d fun EN d => pop d fun WL d => pop d fun UL d =>
  pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H d =>
  pop d fun m d => pop d fun YS d => pop d fun r d => pop d fun RR _ =>
  Nat.rec (motive := fun _ => Bool) (Jn.joint8h V J RH WH G N S nf FL R EN WL UL ET s LN CC H m YS r RR) (fun _ _ => Jn.joint8h V J RH WH G' N S nf FL R EN WL UL ET s LN CC H m YS r RR) k
/-- **the test of a cut in the search from a vertex of degree 8** with the table `HT` of the prices of its star (40 bits for each word): kinds 1, 2 of `cutK8`, and JOINT
(3: grid `G`, 4: grid `G'`) -/
def cutJ8h (V : Vl) (J : Jc) (HT N : Nat) (G G' : Gr) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k e => force k fun k => ite (Nat.blt k 3) (cutK8 N G G' d S) (force (codL S Jn.L29) fun w => force (StarK.f40 HT w) fun p => cutJj8h V J p w N G G' (Nat.sub k 3) e S)
end Tammes.Big.C
