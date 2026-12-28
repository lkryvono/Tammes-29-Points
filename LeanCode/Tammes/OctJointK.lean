import Tammes.OctCutK
import Tammes.JointK

/-! # Kernel check of the cut JOINT for the states of a search with degrees 4 to 8 and a hub of degree 8 or 9 (worker E)

JOINT of Tammes/JointK.lean and Tammes/BigJoint8HK.lean for the states and the formats of Tammes/OctCutK.lean: five quotas. The star of the hub (label 1, degree 8, neighbours 2 to 9) with its second
ring may have its own price `RH` for the word with the code `WH`; its amount is the field 0 of `YS`. All other rings have only vertices of degree at most 7. At most 31 labels.
Kernel file: definitions only. Soundness: Tammes/OctJointOk.lean. Written by work/e/h8/mk6.py. -/

noncomputable section
namespace Tammes.Big.C.L32.O.J
open Tammes.StarK (Vl f64 f40)
open Tammes.Big.C.Jn (Jc ya rl su jface)

/-! ## The loads -/
/-- the ring `i` -/
def rng {α : Type} (S RR i : Nat) (k : Nat → Nat → List Nat → α) : α :=
  force (fd RR (Nat.mul 32 i) 4294967295) fun e => force (Nat.land e 31) fun x => force (fd e 5 31) fun y => force (fd e 10 65535) fun a => k a x (ring S x (dg S x) y)
/-- all vertices of the list have degree at most 7 -/
def lo7 (S : Nat) (L : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun y _ ih => an (Nat.blt (dg S y) 8) ih) L
def rngOK (S n RR i : Nat) : Bool := rng S RR i fun _ x L => an (an (an (idk n x) (Nat.blt 0 (dg S x))) (rngK S n x L)) (lo7 S (List.cons x L))
/-- lane `x` of 192 bits: the amounts of the rings with the vertex `x`, 24 bits for each ring -/
def rlm (S RR r : Nat) : Nat := sm r fun i => rng S RR i fun a x L => Nat.shiftLeft (Nat.mul a (ms 192 (List.cons x L))) (Nat.mul 24 i)
/-- the neighbours of the hub of degree 8, in the order of `turn` -/
def L29 : List Nat := [2, 9, 8, 7, 6, 5, 4, 3]
/-- the label 1 has degree 8 and the neighbours 2 to 9 in this order, of degrees at most 7, and `WH` is the code of these degrees -/
def hubK (S n WH : Nat) : Bool :=
  an (Nat.ble 9 n) (an (Nat.beq (dg S 1) 8) (an (all 8 fun i => an (an (Nat.blt 0 (dg S (Nat.add i 2))) (Nat.blt (dg S (Nat.add i 2)) 8)) (Nat.beq (th S 1 (Nat.add i 2)) (Nat.add 2 (Nat.mod (Nat.add i 7) 8))))
    (Nat.beq (codL S L29) WH)))
/-- the lanes of the labels 1 to 9, the field 7 -/
def HM : Nat := 5660721372412988031236521225922403931062964834850139423776631719285429500491388224750467340666735037261412410758400013866864750453482178543562250518782878357245304844350509798158222777102006512688211962318431695394832742739339395628931326315334094227568297653084711639581528229726488235808060433824904278928542785537287023102321178101628834841509361172686239284262823436047781465394336031312184420067761126666018404782726797060337148290976137253184173481275516316870479107922556016386412660070331517047068670650209505429864775024974115004208390194085298280328885230895104

/-! ## The vertices -/
/-- the vertex `x` is closed; `t`: the degree of the hub, if it is not 8 -/
def clo (t S c x : Nat) : Bool := force (dh t S x) fun d => an (Nat.blt 0 d) (Nat.beq (bt c x) d)
/-- the load of an open vertex -/
def jok (t S c YS RL m x : Nat) : Bool := oor (clo t S c x) (Nat.ble (Nat.add (ya YS x) (su (rl RL x))) m)
/-- the term of a vertex plus `2^48 S0` -/
def jvb (V : Vl) (t S0 S c WL ET YS x : Nat) : Nat :=
  force (dh t S x) fun d => force (bt c x) fun f => force (lm WL x) fun L => force (ya YS x) fun y =>
    ite (Nat.blt 0 d) (Nat.sub (Nat.mul S0 (tl (Nat.sub d f) L 64)) (Nat.mul y (f64 V.L (Nat.sub d 4))))
      (force (kn S x) fun k => mx5 fun j => ite (al S k j)
        (Nat.sub (Nat.mul S0 (Nat.sub (tl (Nat.sub (Nat.add j 4) f) L 96) (fd ET (Nat.mul 48 j) 281474976710655))) (Nat.mul y (f64 V.L j))) 0)
/-- the term of an unseen vertex plus `2^48 S0` -/
def jub (V : Vl) (S0 S UL ET m : Nat) : Nat :=
  mx5 fun j => ite (Nat.blt 0 (qu S j))
    (Nat.sub (Nat.mul S0 (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655))) (Nat.mul m (f64 V.L j))) 0
/-- the prices of the rings -/
def rpr (V : Vl) (S RR r : Nat) : Nat := sm r fun i => rng S RR i fun a x L => Nat.mul a (f40 (V.R (Nat.sub (dg S x) 4)) (codL S L))

/-- **The check JOINT**: the arguments of `angle`, then the amounts -/
def joint (V : Vl) (J : Jc) (RH WH t : Nat) (G : Gr) (N S nf FL R EN WL UL ET s LN CC H m YS r RR : Nat) : Bool :=
  force (nn S) fun n => an (Nat.ble n 31) <| an (Nat.ble r 7) <| an (oor (Nat.beq (ya YS 0) 0) (an (Nat.beq t 8) (hubK S n WH))) <| an (all r fun i => rngOK S n RR i) <| pas S FL 58 nf fun D c =>
  force (Nat.shiftLeft G.one 47) fun hi => force (Nat.add (Nat.mul HM (ya YS 0)) (rlm S RR r)) fun RL => force (Nat.mul 3 m) fun K =>
  force (Nat.shiftLeft (sm R fun i => force (fd EN (Nat.mul 117 i) 166153499473114484112975882535043071) fun e => Nat.shiftLeft (Nat.land e 162259276829213363391578010288127) (Nat.mul 107 (Nat.shiftRight e 107))) 3531) fun EM =>
  an (all nf fun i => fa S FL 58 i fun x y z => jface J G hi D EM CC WL YS RL K (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) x y z) <|
  an (out G hi (Nat.add G.a.AL G.b.AL) (Nat.add G.b.AL G.c.AL) (Nat.add G.c.AL G.a.AL) LN s CC H) <|
  an (oor (Nat.ble N n) (five fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (oor (Nat.beq t 8) (an (Nat.blt 0 n) (an (Nat.blt 0 (dg S 1)) (Nat.beq (bt c 1) 9)))) <|
  an (all n fun i => vok t G S c WL LN s (Nat.add i 1)) <|
  an (all n fun i => jok t S c YS RL m (Nat.add i 1)) <|
  an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u => force (Nat.mul J.o J.S) fun S0 =>
  Nat.blt
    (Nat.add (Nat.mul J.o (Nat.add (sm nf fun i => fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (Nat.mul nf (Nat.mul J.b K)))) (Nat.add (Nat.mul K J.B)
      (Nat.add (Nat.mul S0 (Nat.add (Nat.mul H Rr) (Nat.add (sm5 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655)) (tp (sm n fun i => wt WL (Nat.add i 1))))))
        (Nat.add (sm n fun i => jvb V t S0 S c WL ET YS (Nat.add i 1)) (Nat.mul u (jub V S0 S UL ET m))))))
    (Nat.add (Nat.mul J.o (Nat.mul 70368744177664 nf)) (Nat.add
      (Nat.mul S0 (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm5 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u))))) (Nat.add (Nat.mul (ya YS 0) RH) (rpr V S RR r))))

/-! ## The test of a cut -/
/-- a JOINT cut without its kind; `k = 0`: grid `G`, otherwise `G'` -/
def cutJj (V : Vl) (J : Jc) (RH WH t N : Nat) (G G' : Gr) (k : Nat) (d : List Nat) (S : Nat) : Bool :=
  pop d fun nf d => pop d fun FL d => pop d fun R d => pop d fun EN d => pop d fun WL d => pop d fun UL d =>
  pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H d =>
  pop d fun m d => pop d fun YS d => pop d fun r d => pop d fun RR _ =>
  Nat.rec (motive := fun _ => Bool) (joint V J RH WH t G N S nf FL R EN WL UL ET s LN CC H m YS r RR) (fun _ _ => joint V J RH WH t G' N S nf FL R EN WL UL ET s LN CC H m YS r RR) k
/-- **the test of a cut**, `HT` the table of the prices of the star of the hub (40 bits for each word): kinds 1, 2 of `cutO`, and JOINT (3: grid `G`, 4: grid `G'`) -/
def cutJ (V : Vl) (J : Jc) (HT t N : Nat) (G G' : Gr) (d : List Nat) (w : Nat) : Bool :=
  pop d fun k e => force k fun k => ite (Nat.blt k 3) (cutO t N G G' d w)
    (force (Nat.shiftRight w 3) fun S => force (codL S L29) fun c => force (f40 HT c) fun p => cutJj V J p c t N G G' (Nat.sub k 3) e S)
end Tammes.Big.C.L32.O.J
