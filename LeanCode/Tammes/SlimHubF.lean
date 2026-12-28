import Tammes.SlimF5
import Tammes.SlimHubK

/-! # The known faces with an arbitrary list of rings (worker E, after Tammes/SlimF2.lean to SlimF5.lean of worker A)

`facesT_ok` is `Sl.faces_ok` for `facesT`: the table `VT` of the vertices is any table with the weights, the amounts of the stars and, in the bits 46 to 53, the rings `ρ 0`, …, `ρ (r-1)`; the rings need not
come from the state. Written by work/e/o29/slim/mk1.py. -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Slg
open Finset
open scoped Classical
open Tammes.Packed
open Grid (ndv4)
open CertK (Small up lw up_eq lw_eq)
open Tammes.Cut (jd NN)
open Sl

/-! ## The vertices -/
section vert
variable {ρ : ℕ → Cut.Row} {r WL YS : ℕ}
/-- the rings with the vertex `x`, bit `i` for the ring `i` -/
def rgx (ρ : ℕ → Cut.Row) (r x : ℕ) : ℕ := packSum 1 r fun i => if x ∈ (ρ i).marks then 1 else 0
theorem rgx_bit (x : ℕ) {i : ℕ} (hi : i < r) : (rgx ρ r x).testBit i = decide (x ∈ (ρ i).marks) := by
  unfold rgx
  rw [testBit_pack (by norm_num) (fun j _ => by split_ifs <;> norm_num), Nat.div_one, Nat.mod_one]
  split_ifs with c <;> simp [c, hi]
theorem rgx_lt (r8 : r ≤ 8) (x : ℕ) : rgx ρ r x < 256 :=
  lt_of_lt_of_le (packSum_lt 1 r _ fun j _ => by split_ifs <;> norm_num) (by rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) r8)
variable {WL YS : ℕ}
def vx (ρ : ℕ → Cut.Row) (WL YS r x : ℕ) : ℕ := wt WL x + 2 ^ 26 * Jn.ya YS x + 2 ^ 46 * rgx ρ r x + 2 ^ 56 * x
theorem wt_lt (x : ℕ) : wt WL x < 2 ^ 23 := Nat.and_lt_two_pow _ (by norm_num)
theorem ya_lt (x : ℕ) : Jn.ya YS x < 2 ^ 16 := Nat.and_lt_two_pow _ (by norm_num)
theorem vx_lt (r8 : r ≤ 8) {x : ℕ} (hx : x < 32) : vx ρ WL YS r x < 2 ^ 64 := by
  have := wt_lt (WL := WL) x; have := ya_lt (YS := YS) x; have := rgx_lt (ρ := ρ) r8 x; unfold vx; omega
theorem vt_eq {VT : ℕ} (hVT : VT = packSum 64 32 (vx ρ WL YS r)) (r8 : r ≤ 8) {x : ℕ} (hx : x < 32) : vt VT (8 * x) = vx ρ WL YS r x := by
  rw [hVT]
  show (_ >>> (8 * (8 * x))) &&& (2 ^ 64 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, show 8 * (8 * x) = 64 * x by ring, ← slot_eq]
  exact slot_packSum 64 32 _ (fun x hx => vx_lt r8 hx) x hx
/-- the amount of the ring `i` if it has the property `D` -/
def lnr (ρ : ℕ → Cut.Row) (D : Cut.Row → Prop) (i : ℕ) : ℕ := if D (ρ i) then (ρ i).amt % 65536 else 0
theorem lnr_le (ρ : ℕ → Cut.Row) (D : Cut.Row → Prop) (i : ℕ) : lnr ρ D i ≤ 65535 := by unfold lnr; split_ifs <;> omega
/-- the amounts of the rings that meet a set of vertices -/
def rsum (ρ : ℕ → Cut.Row) (r : ℕ) (D : Cut.Row → Prop) : ℕ := ∑ i ∈ range r, lnr ρ D i
theorem rsum_le (r8 : r ≤ 8) (D : Cut.Row → Prop) : rsum ρ r D ≤ 524280 := by
  refine (sum_le_sum fun i _ => lnr_le ρ D i).trans ?_
  rw [sum_const, card_range, smul_eq_mul]; omega
/-- the lanes of `rgs` -/
theorem rgs_rep {W n o O b RR : ℕ} {f : ℕ → ℕ} (am : ∀ i < r, Nat.land (Nat.shiftRight RR (Nat.add (Nat.mul 32 i) 10)) 65535 = (ρ i).amt % 65536) (W0 : 64 ≤ W) (r8 : r ≤ 8) (ro : Rep W n o (fun _ => 1) 1) (rO : Rep W n O f b) (hb : b < 2 ^ W) (D : ℕ → Cut.Row → Prop)
    (h : ∀ k < n, ∀ i < r, (f k).testBit (46 + i) = true ↔ D k (ρ i)) : Rep W n (rgs o O r RR) (fun k => rsum ρ r (D k)) 524280 := by
  refine ⟨?_, fun k _ => rsum_le r8 _⟩
  unfold rgs rsum
  rw [sm_eq, packSum_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have q := rO.fld (p := 46 + i) (c := 1) (by omega) ro hb (by rw [one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [am i hi]
  refine ((q.mul ((ρ i).amt % 65536)).eq).trans (packSum_congr _ _ fun k hk => ?_)
  have e : f k >>> (46 + i) &&& 1 = ((f k).testBit (46 + i)).toNat := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
  rw [e]; unfold lnr
  by_cases c : D k (ρ i)
  · rw [(h k hk i hi).mpr c, if_pos c]; exact mul_one _
  · rw [Bool.eq_false_iff.mpr fun a => c ((h k hk i hi).mp a), if_neg c]; exact mul_zero _
theorem vx_bit (r8 : r ≤ 8) (x : ℕ) {i : ℕ} (hi : i < r) : (vx ρ WL YS r x).testBit (46 + i) = true ↔ x ∈ (ρ i).marks := by
  have h1 := wt_lt (WL := WL) x
  have h2 := ya_lt (YS := YS) x
  have e : vx ρ WL YS r x / 2 ^ 46 = rgx ρ r x + 2 ^ 10 * x := by unfold vx; omega
  have b := rgx_lt (ρ := ρ) r8 x
  rw [add_comm 46 i, ← Nat.testBit_div_two_pow, e]
  have : (rgx ρ r x + 2 ^ 10 * x).testBit i = (rgx ρ r x).testBit i := by
    have h := Nat.testBit_mod_two_pow (rgx ρ r x + 2 ^ 10 * x) 10 i
    rw [show (rgx ρ r x + 2 ^ 10 * x) % 2 ^ 10 = rgx ρ r x by omega] at h
    rw [h]; simp [show i < 10 by omega]
  rw [this, rgx_bit x hi, decide_eq_true_iff]
end vert

/-- the numbers of a side: vertices `a1`, `a2`, third vertex `a3`; `e` the record with its flag -/
def fF (ρ : ℕ → Cut.Row) (YS r a1 a2 a3 : ℕ) : ℕ := Jn.ya YS a1 + Jn.ya YS a2 + Jn.ya YS a3 + rsum ρ r fun R => (a1 ∈ R.marks ∨ a2 ∈ R.marks) ∨ a3 ∈ R.marks
def fE (ρ : ℕ → Cut.Row) (YS r K e a1 a2 : ℕ) : ℕ := if e >>> 107 &&& 1 = 1 then Jn.ya YS a1 + Jn.ya YS a2 + rsum ρ r (fun R => a1 ∈ R.marks ∨ a2 ∈ R.marks) else K
/-! numbers of one lane -/
section lane
variable {ρ : ℕ → Cut.Row} {WL YS r : ℕ} (r8 : r ≤ 8) (a1 a2 a3 : ℕ)
include r8
theorem ln3 : (vx ρ WL YS r a1 + vx ρ WL YS r a2 + vx ρ WL YS r a3) >>> 26 &&& 1048575 = Jn.ya YS a1 + Jn.ya YS a2 + Jn.ya YS a3 := by
  have b1 := wt_lt (WL := WL) a1; have b2 := wt_lt (WL := WL) a2; have b3 := wt_lt (WL := WL) a3
  have c1 := ya_lt (YS := YS) a1; have c2 := ya_lt (YS := YS) a2; have c3 := ya_lt (YS := YS) a3
  have d1 := rgx_lt (ρ := ρ) r8 a1; have d2 := rgx_lt (ρ := ρ) r8 a2; have d3 := rgx_lt (ρ := ρ) r8 a3
  rw [n26, Nat.shiftRight_eq_div_pow]; unfold vx; omega
theorem ln2 : (vx ρ WL YS r a1 + vx ρ WL YS r a2) >>> 26 &&& 1048575 = Jn.ya YS a1 + Jn.ya YS a2 := by
  have b1 := wt_lt (WL := WL) a1; have b2 := wt_lt (WL := WL) a2
  have c1 := ya_lt (YS := YS) a1; have c2 := ya_lt (YS := YS) a2
  have d1 := rgx_lt (ρ := ρ) r8 a1; have d2 := rgx_lt (ρ := ρ) r8 a2
  rw [n26, Nat.shiftRight_eq_div_pow]; unfold vx; omega
omit r8 in
theorem lnw : (vx ρ WL YS r a1 + vx ρ WL YS r a2) &&& 67108863 = wt WL a1 + wt WL a2 := by
  have b1 := wt_lt (WL := WL) a1; have b2 := wt_lt (WL := WL) a2
  rw [show (67108863 : ℕ) = 2 ^ 26 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; unfold vx; omega
omit r8 in
theorem fF_rot (a1 a2 a3 : ℕ) : fF ρ YS r a2 a3 a1 = fF ρ YS r a1 a2 a3 := by
  unfold fF
  rw [show (fun R : Cut.Row => (a2 ∈ R.marks ∨ a3 ∈ R.marks) ∨ a1 ∈ R.marks) = fun R => (a1 ∈ R.marks ∨ a2 ∈ R.marks) ∨ a3 ∈ R.marks by funext R; exact propext (by tauto)]; ring
theorem fF_le : fF ρ YS r a1 a2 a3 ≤ 1048575 := by
  have c1 := ya_lt (YS := YS) a1; have c2 := ya_lt (YS := YS) a2; have c3 := ya_lt (YS := YS) a3
  have := rsum_le (ρ := ρ) r8 fun R => (a1 ∈ R.marks ∨ a2 ∈ R.marks) ∨ a3 ∈ R.marks
  unfold fF; omega
theorem fE_ln {K e : ℕ} (hK : K ≤ 262144) : (((vx ρ WL YS r a1 + vx ρ WL YS r a2) >>> 26 &&& 1048575) + rsum ρ r (fun R => a1 ∈ R.marks ∨ a2 ∈ R.marks) &&& 1048575 * (e >>> 107 &&& 1)) + K * (1 - (e >>> 107 &&& 1))
    = fE ρ YS r K e a1 a2 ∧ fE ρ YS r K e a1 a2 ≤ 1048575 := by
  have c1 := ya_lt (YS := YS) a1; have c2 := ya_lt (YS := YS) a2
  have := rsum_le (ρ := ρ) r8 fun R => a1 ∈ R.marks ∨ a2 ∈ R.marks
  rw [ln2 r8]; unfold fE
  have l : e >>> 107 &&& 1 ≤ 1 := Nat.and_le_right
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp l with c | c
  · rw [c, if_neg (by norm_num)]; simp; omega
  · rw [c, if_pos rfl, mul_one, n26, Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
end lane

section simd
local macro "fx " a:ident b:ident h:ident : tactic => `(tactic| (have h' := Jn.force_ex $h; clear $h; obtain ⟨$a, $b, $h⟩ := h'))
local macro "fa " a:ident h:ident : tactic => `(tactic| (have h' := an_iff.mp $h; clear $h; obtain ⟨$a, $h⟩ := h'))

variable {ρ : ℕ → Cut.Row} {g m nc nf r RR K M E0 E1 E2 X Y Z WL YS : ℕ} {J : Jn.Jc} {B : List (List ℕ)} {T0 : List T8} {k : Bool} {e0 e1 e2 x y z Mf : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **The operations on the lanes are right.** -/
theorem simd_ok (am : ∀ i < r, Nat.land (Nat.shiftRight RR (Nat.add (Nat.mul 32 i) 10)) 65535 = (ρ i).amt % 65536) (g3 : 3 ≤ g) (hB : ∀ L ∈ B, L.length ≤ g) (hT : ∀ L ∈ B, ∀ r ∈ L, ∀ i ≤ m, ∀ c, tf c r i ≤ 524287) (hR : T0.length = B.length) (JS : J.S ≤ 1048576) (Jq : J.q ≤ 1048576) (Jb : J.b ≤ 2 ^ 60)
    (r8 : r ≤ 8) (hK : K ≤ 262144) (hn : nf ≤ 4 * nc)
    (r0 : Rep (50 * g) (4 * nc) E0 e0 (2 ^ 108 - 1)) (r1 : Rep (50 * g) (4 * nc) E1 e1 (2 ^ 108 - 1)) (r2 : Rep (50 * g) (4 * nc) E2 e2 (2 ^ 108 - 1))
    (hx : ∀ i < 4 * nc, x i < 32) (hy : ∀ i < 4 * nc, y i < 32) (hz : ∀ i < 4 * nc, z i < 32)
    (rx : Rep (50 * g) (4 * nc) X (fun i => vx ρ WL YS r (x i)) (2 ^ 64 - 1)) (ry : Rep (50 * g) (4 * nc) Y (fun i => vx ρ WL YS r (y i)) (2 ^ 64 - 1))
    (rz : Rep (50 * g) (4 * nc) Z (fun i => vx ρ WL YS r (z i)) (2 ^ 64 - 1)) (rM : Rep (50 * g) (4 * nc) M Mf (2 ^ 48))
    (h : simd g J (core (tabs m B) T0) nc nf r RR K M E0 E1 E2 X Y Z k = true) :
    k = true ∧ (∀ i < nf, x i < y i ∧ x i < z i)
    ∧ (∀ j < 3 * (4 * nc), 3 * neg (rb (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107)) ≤ 2 * ra (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107) + 3 * pos (rb (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107))
        ∧ 3 * neg (rb (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107)) + 9 * neg (rc (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107))
          ≤ ra (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107) + (3 * pos (rb (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107)) + 9 * pos (rc (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107))))
    ∧ ∃ v : ℕ → ℕ → ℕ, (∀ c j, v c j = lvv J.S J.q K (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107) (wt WL (cat3 (4 * nc) x y z j) + wt WL (cat3 (4 * nc) y z x j))
          (fF ρ YS r (cat3 (4 * nc) x y z j) (cat3 (4 * nc) y z x j) (cat3 (4 * nc) z x y j)) (fE ρ YS r K (eks (4 * nc) e0 e1 e2 y z j) (cat3 (4 * nc) x y z j) (cat3 (4 * nc) y z x j)) c)
        ∧ ∀ i < nf, ∀ L ∈ B, ∀ r' ∈ L, ∀ i0 i1 i2, i0 + i1 + i2 = m → cval v i r' i0 + cval v (4 * nc + i) r' i1 + cval v (2 * (4 * nc) + i) r' i2 + 70368744177664
            ≤ Mf i + J.b * fF ρ YS r (x i) (y i) (z i) + 262144 * ((∑ c ∈ range 8, v c i) + (∑ c ∈ range 8, v c (4 * nc + i)) + ∑ c ∈ range 8, v c (2 * (4 * nc) + i)) := by
  obtain ⟨n, hn'⟩ : ∃ n, n = 4 * nc := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 50 * g := ⟨_, rfl⟩
  have W0 : 150 ≤ W := by omega
  have P : ∀ t ≤ 150, 2 ^ t ≤ 2 ^ W := fun t ht => Nat.pow_le_pow_right (by norm_num) (by omega)
  have P1 := P 150 le_rfl
  unfold simd at h
  fx s hs h
  fx one hone h
  fx o1 ho1 h
  fx on1 hon1 h
  fx o ho h
  fx o31 ho31 h
  fx h32 hh32 h
  fx xs hxs h
  fx ys hys h
  fx zs hzs h
  fa t1 h
  fa t2 h
  fx fl hfl h
  fx E hE h
  fx Fl hFl h
  fx a ha h
  fx gb hgb h
  fx gc hgc h
  fx gt hgt h
  fx bp hbp h
  fx bn hbn h
  fx cp hcp h
  fx cn hcn h
  fx H4 hH4 h
  fa t3 h
  fa t4 h
  fx V1 hV1 h
  fx V2 hV2 h
  fx V3 hV3 h
  fx s2 hs2 h
  fx o2 ho2 h
  fx m20 hm20 h
  fx f hf h
  fx e he h
  fx H5 hH5 h
  fx pa hpa h
  fx na hna h
  fx pc hpc h
  fx nq hnq h
  fx AU hAU h
  fx AL hAL h
  fx QU hQU h
  fx QL hQL h
  fx NU hNU h
  fx NL hNL h
  fx XU hXU h
  fx XL hXL h
  fx ss hss h
  fa t5 h
  fx sf hsf h
  fx Zf hZf h
  fa t6 h
  fa hC h
  have hk := h
  clear h
  have hs : s = W * n := by rw [← hs, hn', hW]; show 4 * (50 * g) * nc = _; ring
  have hone : one = 2 ^ (W * n) - 1 := by rw [← hone, pw_eq, hs]; rfl
  rw [← hn', ← hW] at r0 r1 r2 rx ry rz rM
  rw [← hn'] at hn hx hy hz ⊢
  -- ones
  have O1 : Rep W n o1 (fun _ => 1) 1 := by
    rw [← ho1, show on (Nat.mul 50 g) (Nat.mul 4 nc) = on W n by rw [hW, hn']; rfl]; exact rep_on (by omega) n
  clear ho1
  have ON : Rep W nf on1 (fun _ => 1) 1 := by
    rw [← hon1, show on (Nat.mul 50 g) nf = on W nf by rw [hW]; rfl]; exact rep_on (by omega) nf
  clear hon1
  have O : Rep W (3 * n) o (fun _ => 1) 1 := by rw [← ho, hs]; exact O1.cat1
  clear ho
  have O31 : Rep W n o31 (fun _ => 31) 31 := by rw [← ho31]; exact O1.cst 31
  clear ho31
  have R32 : Rep W nf h32 (fun _ => 2 ^ 5) 32 := by rw [← hh32]; exact ON.cst 32
  clear hh32
  -- the numbers of the vertices
  have lab : ∀ a < 32, vx ρ WL YS r a >>> 56 &&& 31 = a := fun a ha => by
    have h1 := wt_lt (WL := WL) a; have h2 := ya_lt (YS := YS) a; have h3 := rgx_lt (ρ := ρ) r8 a
    rw [show (31 : ℕ) = 2 ^ 5 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; unfold vx; omega
  have fl56 : ∀ {A : ℕ} {q : ℕ → ℕ}, (∀ i < n, q i < 32) → Rep W n A (fun i => vx ρ WL YS r (q i)) (2 ^ 64 - 1) → Rep W n ((A >>> 56) &&& o31) q 31 := fun {A q} hq rA =>
    (rA.fld (p := 56) (by omega) O31 (by have := P 64 (by norm_num); omega) (lt_of_lt_of_le (by norm_num) (P 62 (by norm_num)))).congr fun i hi => lab _ (hq i hi)
  have Rxs : Rep W n xs x 31 := by rw [← hxs]; exact fl56 hx rx
  clear hxs
  have Rys : Rep W n ys y 31 := by rw [← hys]; exact fl56 hy ry
  clear hys
  have Rzs : Rep W n zs z 31 := by rw [← hzs]; exact fl56 hz rz
  clear hzs
  have lt5 : ∀ a < 2 ^ 10, a < 2 ^ W := fun a ha => ha.trans_le (P 10 (by norm_num))
  have c1 : ∀ i < nf, x i < y i := fun i hi => by
    have := ((Rys.add O31).sub Rxs fun i hi => by have := hx i hi; omega).has (t := 5) (by omega) (lt5 _ (by norm_num)) R32 (by omega) hn t1 i hi
    have := Nat.ge_two_pow_of_testBit this; omega
  clear t1
  have c2 : ∀ i < nf, x i < z i := fun i hi => by
    have := ((Rzs.add O31).sub Rxs fun i hi => by have := hx i hi; omega).has (t := 5) (by omega) (lt5 _ (by norm_num)) R32 (by omega) hn t2 i hi
    have := Nat.ge_two_pow_of_testBit this; omega
  clear t2
  -- the records
  have Rfl : Rep W n fl (fun i => if y i < z i then 0 else 2 ^ 106) (2 ^ 106) := by
    rw [← hfl]
    have q := ((O1.cst 32).sub (((Rzs.add O31).sub Rys fun i hi => by have := hy i hi; omega).and (O1.cst 32) (lt5 _ (by norm_num)) (lt5 _ (by norm_num))) fun i _ => Nat.and_le_right).shl 101
    refine (q.congr (g := fun i => if y i < z i then 0 else 2 ^ 106) fun i hi => ?_).mono fun i _ => by split_ifs <;> norm_num
    rw [bit32 (hy i hi) (hz i hi)]
    split_ifs <;> norm_num
  clear hfl
  have RE : Rep W (3 * n) E (eks n e0 e1 e2 y z) (2 ^ 108 - 1) := by
    rw [← hE, hs]
    exact r0.cat (r1.xor (by omega) Rfl 108 (by norm_num) (by norm_num) (by omega)) (r2.xor (by omega) (O1.cst 81129638414606681695789005144064) 108 (by norm_num) (by norm_num) (by omega)) (2 ^ 108 - 1) le_rfl le_rfl le_rfl
  clear hE
  have hE108 : 2 ^ 108 - 1 < 2 ^ W := by have := P 108 (by norm_num); omega
  have RFl : Rep W (3 * n) Fl (fun j => eks n e0 e1 e2 y z j >>> 107 &&& 1) 1 := by rw [← hFl]; exact RE.fld (by omega) O hE108 (lt_of_lt_of_le (by norm_num) (P 108 (by norm_num)))
  clear hFl
  generalize eks n e0 e1 e2 y z = ek at *
  have Ra : Rep W (3 * n) a (fun j => ra (ek j % 2 ^ 107)) 67108863 := by
    rw [← ha]; exact (RE.and (O.cst 67108863) hE108 (lt_of_lt_of_le (by norm_num) (P 27 (by norm_num)))).congr fun j _ => (fields _).1
  have Rgb : Rep W (3 * n) gb (fun j => rb (ek j % 2 ^ 107)) 134217727 := by
    rw [← hgb]; exact (RE.fld (p := 26) (by omega) (O.cst 134217727) hE108 (lt_of_lt_of_le (by norm_num) (P 53 (by norm_num)))).congr fun j _ => (fields _).2.1
  clear hgb
  have Rgc : Rep W (3 * n) gc (fun j => rc (ek j % 2 ^ 107)) 134217727 := by
    rw [← hgc]; exact (RE.fld (p := 53) (by omega) (O.cst 134217727) hE108 (lt_of_lt_of_le (by norm_num) (P 80 (by norm_num)))).congr fun j _ => (fields _).2.2.1
  clear hgc
  have Rgt : Rep W (3 * n) gt (fun j => rt (ek j % 2 ^ 107)) 134217727 := by
    rw [← hgt]; exact (RE.fld (p := 80) (by omega) (O.cst 134217727) hE108 (lt_of_lt_of_le (by norm_num) (P 107 (by norm_num)))).congr fun j _ => (fields _).2.2.2
  clear hgt
  have Rbp : Rep W (3 * n) bp (fun j => pos (rb (ek j % 2 ^ 107))) 67108863 := by rw [← hbp]; exact (Rep.sgn (by omega) O Rgb (by norm_num)).2
  clear hbp
  have Rbn : Rep W (3 * n) bn (fun j => neg (rb (ek j % 2 ^ 107))) 67108863 := by rw [← hbn]; exact (Rep.sgn (by omega) O Rgb (by norm_num)).1
  clear hbn
  have Rcp : Rep W (3 * n) cp (fun j => pos (rc (ek j % 2 ^ 107))) 67108863 := by rw [← hcp]; exact (Rep.sgn (by omega) O Rgc (by norm_num)).2
  clear hcp
  have Rcn : Rep W (3 * n) cn (fun j => neg (rc (ek j % 2 ^ 107))) 67108863 := by rw [← hcn]; exact (Rep.sgn (by omega) O Rgc (by norm_num)).1
  clear hcn
  have Rtp : Rep W (3 * n) (pst o gt) (fun j => pos (rt (ek j % 2 ^ 107))) 67108863 := (Rep.sgn (by omega) O Rgt (by norm_num)).2
  have Rtn : Rep W (3 * n) (ngt o gt) (fun j => neg (rt (ek j % 2 ^ 107))) 67108863 := (Rep.sgn (by omega) O Rgt (by norm_num)).1
  -- the multipliers
  have RH4 : Rep W (3 * n) H4 (fun _ => 2 ^ 40) (2 ^ 40) := by rw [← hH4]; exact (O.shl 40).congr fun _ _ => by norm_num
  clear hH4
  have p60 : ∀ a < 2 ^ 60, a < 2 ^ W := fun a ha => ha.trans_le (P 60 (by norm_num))
  have c3 : ∀ j < 3 * n, 3 * neg (rb (ek j % 2 ^ 107)) ≤ 2 * ra (ek j % 2 ^ 107) + 3 * pos (rb (ek j % 2 ^ 107)) := fun j hj => by
    have := (((RH4.add (Ra.mul 2)).add (Rbp.mul 3)).sub (Rbn.mul 3) fun j hj => by have := Rbn.le j hj; omega).has (by omega) (p60 _ (by norm_num)) RH4 (by omega) le_rfl t3 j hj
    have := Nat.ge_two_pow_of_testBit this; omega
  clear t3
  have c4 : ∀ j < 3 * n, 3 * neg (rb (ek j % 2 ^ 107)) + 9 * neg (rc (ek j % 2 ^ 107)) ≤ ra (ek j % 2 ^ 107) + (3 * pos (rb (ek j % 2 ^ 107)) + 9 * pos (rc (ek j % 2 ^ 107))) := fun j hj => by
    have := (((RH4.add Ra).add ((Rbp.mul 3).add (Rcp.mul 9))).sub ((Rbn.mul 3).add (Rcn.mul 9)) fun j hj => by have := Rbn.le j hj; have := Rcn.le j hj; omega).has (by omega) (p60 _ (by norm_num)) RH4 (by omega) le_rfl t4 j hj
    have := Nat.ge_two_pow_of_testBit this; omega
  clear t4
  -- the loads
  have vv : ∀ {A A' A'' : ℕ} {q q' q'' : ℕ → ℕ}, Rep W n A (fun i => vx ρ WL YS r (q i)) (2 ^ 64 - 1) → Rep W n A' (fun i => vx ρ WL YS r (q' i)) (2 ^ 64 - 1) → Rep W n A'' (fun i => vx ρ WL YS r (q'' i)) (2 ^ 64 - 1) →
      Rep W (3 * n) (A + (A' <<< s + A'' <<< (2 * s))) (fun j => vx ρ WL YS r (cat3 n q q' q'' j)) (2 ^ 64 - 1) := fun rA rA' rA'' => by
    rw [hs]; exact (rA.cat rA' rA'' _ le_rfl le_rfl le_rfl).congr fun j _ => cat3_comp _ _ _ _
  have RV1 : Rep W (3 * n) V1 (fun j => vx ρ WL YS r (cat3 n x y z j)) (2 ^ 64 - 1) := by rw [← hV1]; exact vv rx ry rz
  clear hV1
  have RV2 : Rep W (3 * n) V2 (fun j => vx ρ WL YS r (cat3 n y z x j)) (2 ^ 64 - 1) := by rw [← hV2]; exact vv ry rz rx
  clear hV2
  have RV3 : Rep W (3 * n) V3 (fun j => vx ρ WL YS r (cat3 n z x y j)) (2 ^ 64 - 1) := by rw [← hV3]; exact vv rz rx ry
  clear hV3
  have ca : ∀ {q q' q'' : ℕ → ℕ}, (∀ i < n, q i < 32) → (∀ i < n, q' i < 32) → (∀ i < n, q'' i < 32) → ∀ j < 3 * n, cat3 n q q' q'' j < 32 := fun h1 h2 h3 j hj => by
    obtain ⟨i, hi, rfl | rfl | rfl⟩ := lane3 hj
    · rw [cat3_0 hi]; exact h1 _ hi
    · rw [cat3_1 hi]; exact h2 _ hi
    · rw [cat3_2 hi]; exact h3 _ hi
  have ha1 := ca hx hy hz
  have ha2 := ca hy hz hx
  have ha3 := ca hz hx hy
  have cc : ∀ i < n, cat3 n x y z i = x i ∧ cat3 n y z x i = y i ∧ cat3 n z x y i = z i := fun i hi => ⟨cat3_0 hi, cat3_0 hi, cat3_0 hi⟩
  have ff1 : ∀ i < n, fF ρ YS r (cat3 n x y z (n + i)) (cat3 n y z x (n + i)) (cat3 n z x y (n + i)) = fF ρ YS r (x i) (y i) (z i) := fun i hi => by
    rw [cat3_1 hi, cat3_1 hi, cat3_1 hi]; exact fF_rot _ _ _
  generalize cat3 n x y z = a1 at *
  generalize cat3 n y z x = a2 at *
  generalize cat3 n z x y = a3 at *
  have p70 : ∀ a < 2 ^ 70, a < 2 ^ W := fun a ha => ha.trans_le (P 70 (by norm_num))
  have Rs2 : Rep W (3 * n) s2 (fun j => vx ρ WL YS r (a1 j) + vx ρ WL YS r (a2 j)) (2 ^ 64 - 1 + (2 ^ 64 - 1)) := by rw [← hs2]; exact RV1.add RV2
  clear hs2
  have Ro2 : Rep W (3 * n) o2 (fun j => vx ρ WL YS r (a1 j) ||| vx ρ WL YS r (a2 j)) (2 ^ 64 - 1) := by rw [← ho2]; exact RV1.or RV2 64 (by norm_num) (by norm_num) (by omega)
  clear ho2
  have R20 : Rep W (3 * n) m20 (fun _ => 1048575) 1048575 := by rw [← hm20]; exact O.cst _
  clear hm20
  have Rf : Rep W (3 * n) f (fun j => fF ρ YS r (a1 j) (a2 j) (a3 j)) 1048575 := by
    rw [← hf]
    have q1 := (Rs2.add RV3).fld (p := 26) (by omega) R20 (p70 _ (by norm_num)) (p70 _ (by norm_num))
    have q2 := rgs_rep (ρ := ρ) am (by omega) r8 O (Ro2.or RV3 64 (by norm_num) (by norm_num) (by omega)) (p70 _ (by norm_num)) (fun j R => (a1 j ∈ R.marks ∨ a2 j ∈ R.marks) ∨ a3 j ∈ R.marks) fun j _ i hi => by
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, vx_bit r8 _ hi, vx_bit r8 _ hi, vx_bit r8 _ hi]
    exact ((q1.add q2).congr (g := fun j => fF ρ YS r (a1 j) (a2 j) (a3 j)) fun j _ => by rw [ln3 r8]; rfl).mono fun j _ => fF_le r8 _ _ _
  clear hf
  have Re : Rep W (3 * n) e (fun j => fE ρ YS r K (ek j) (a1 j) (a2 j)) 1048575 := by
    rw [← he]
    have q1 := Rs2.fld (p := 26) (by omega) R20 (p70 _ (by norm_num)) (p70 _ (by norm_num))
    have q2 := rgs_rep (ρ := ρ) am (by omega) r8 O Ro2 (p70 _ (by norm_num)) (fun j R => a1 j ∈ R.marks ∨ a2 j ∈ R.marks) fun j _ i hi => by
      rw [Nat.testBit_or, Bool.or_eq_true, vx_bit r8 _ hi, vx_bit r8 _ hi]
    have q3 := ((q1.add q2).and (RFl.mulr 1048575) (p70 _ (by norm_num)) (p70 _ (by norm_num))).add ((O.sub RFl fun j hj => RFl.le j hj).mul K)
    exact (q3.congr (g := fun j => fE ρ YS r K (ek j) (a1 j) (a2 j)) fun j _ => (fE_ln r8 (a1 j) (a2 j) hK).1).mono fun j _ => (fE_ln (WL := WL) r8 (a1 j) (a2 j) hK).2
  clear he
  have RH5 : Rep W (3 * n) H5 (fun _ => 2 ^ 49) (2 ^ 49) := by rw [← hH5]; exact (O.shl 49).congr fun _ _ => by norm_num
  clear hH5
  -- the factors
  let M1 := J.S * 134217728 + J.q * 1048576
  have hM1 : M1 < 2 ^ 49 := by
    have h1 : J.S * 134217728 ≤ 1048576 * 134217728 := Nat.mul_le_mul_right _ JS
    have h2 : J.q * 1048576 ≤ 1048576 * 1048576 := Nat.mul_le_mul_right _ Jq
    show J.S * 134217728 + J.q * 1048576 < _; omega
  have Rpa : Rep W (3 * n) pa (fun j => J.S * (ra (ek j % 2 ^ 107) + 2 * fF ρ YS r (a1 j) (a2 j) (a3 j))) M1 := by
    rw [← hpa]; exact ((Ra.add (Rf.mul 2)).mul J.S).mono fun j hj => (((Ra.add (Rf.mul 2)).mul J.S).le j hj).trans ((Nat.mul_le_mul_left _ (by norm_num)).trans (Nat.le_add_right _ _))
  clear hpa
  have Rna : Rep W (3 * n) na (fun j => J.S * (wt WL (a1 j) + wt WL (a2 j) + 2 * K)) M1 := by
    rw [← hna]
    have q := (((Rs2.and (O.cst 67108863) (p70 _ (by norm_num)) (p70 _ (by norm_num))).add (O.mul (2 * K))).mul J.S)
    have q := q.congr (g := fun j => J.S * (wt WL (a1 j) + wt WL (a2 j) + 2 * K)) fun j _ => by rw [lnw, mul_one]
    exact q.mono fun j _ => (Nat.mul_le_mul_left _ (show _ ≤ 134217728 by have := wt_lt (WL := WL) (a1 j); have := wt_lt (WL := WL) (a2 j); omega)).trans (Nat.le_add_right _ _)
  clear hna
  have Rpc : Rep W (3 * n) pc (fun j => J.S * pos (rc (ek j % 2 ^ 107)) + J.q * fE ρ YS r K (ek j) (a1 j) (a2 j)) M1 := by
    rw [← hpc]; exact ((Rcp.mul J.S).add (Re.mul J.q)).mono fun j hj => add_le_add (Nat.mul_le_mul_left _ ((Rcp.le j hj).trans (by norm_num))) (Nat.mul_le_mul_left _ ((Re.le j hj).trans (by norm_num)))
  clear hpc
  have Rnq : Rep W (3 * n) nq (fun j => J.S * neg (rc (ek j % 2 ^ 107)) + J.q * fF ρ YS r (a1 j) (a2 j) (a3 j)) M1 := by
    rw [← hnq]; exact ((Rcn.mul J.S).add (Rf.mul J.q)).mono fun j hj => add_le_add (Nat.mul_le_mul_left _ ((Rcn.le j hj).trans (by norm_num))) (Nat.mul_le_mul_left _ ((Rf.le j hj).trans (by norm_num)))
  clear hnq
  have sm : ∀ {A : ℕ} {q : ℕ → ℕ}, Rep W (3 * n) A q 67108863 → Rep W (3 * n) (J.S * A) (fun j => J.S * q j) M1 := fun r => (r.mul J.S).mono fun j hj => (Nat.mul_le_mul_left _ ((r.le j hj).trans (by norm_num))).trans (Nat.le_add_right _ _)
  let v : ℕ → ℕ → ℕ := fun c j => lvv J.S J.q K (ek j % 2 ^ 107) (wt WL (a1 j) + wt WL (a2 j)) (fF ρ YS r (a1 j) (a2 j) (a3 j)) (fE ρ YS r K (ek j) (a1 j) (a2 j)) c
  have F : Fac g n ⟨AU, AL, NU, NL, QU, QL, XU, XL⟩ v M1 := by
    constructor <;> rw [← hW]
    · show Rep _ _ AU _ _; rw [← hAU]; exact RH5.psub (by omega) Rpa Rna hM1
    · show Rep _ _ AL _ _; rw [← hAL]; exact RH5.psub (by omega) Rna Rpa hM1
    · show Rep _ _ NU _ _; rw [← hNU]; exact sm Rbp
    · show Rep _ _ NL _ _; rw [← hNL]; exact sm Rbn
    · show Rep _ _ QU _ _; rw [← hQU]; exact RH5.psub (by omega) Rpc Rnq hM1
    · show Rep _ _ QL _ _; rw [← hQL]; exact RH5.psub (by omega) Rnq Rpc hM1
    · show Rep _ _ XU _ _; rw [← hXU]; exact sm Rtp
    · show Rep _ _ XL _ _; rw [← hXL]; exact sm Rtn
  clear hAU hAL hQU hQL hNU hNL hXU hXL
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := id F
  rw [← hW] at f0 f1 f2 f3 f4 f5 f6 f7
  have Rss : Rep W (3 * n) ss (fun j => ∑ c ∈ range 8, v c j) (8 * M1) := by
    rw [← hss]
    refine (((f0.add f1).add ((f2.add f3).add ((f4.add f5).add (f6.add f7)))).congr fun j _ => ?_).mono fun j hj => ?_
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
    · have := f0.le j hj; have := f1.le j hj; have := f2.le j hj; have := f3.le j hj; have := f4.le j hj; have := f5.le j hj; have := f6.le j hj; have := f7.le j hj
      simp only [sum_range_succ, range_zero, sum_empty, zero_add]; omega
  clear hss
  have hv : ∀ j < 3 * n, ∑ c ∈ range 8, v c j < 2 ^ 28 := Rss.below (by omega) (p70 _ (by omega)) (t := 28) (by have := O.cst (2 ^ W - 2 ^ 28); rwa [show 2 ^ W - 2 ^ 28 = Nat.sub (pw (Nat.mul 50 g)) 268435456 by rw [pw_eq, hW]; rfl] at this ⊢) (by omega) (beq_iff.mp t5)
  clear t5
  have Rss := Rss.mono fun j hj => (hv j hj).le
  have Rsf : Rep W n sf (fun i => (∑ c ∈ range 8, v c i) + (∑ c ∈ range 8, v c (n + i)) + ∑ c ∈ range 8, v c (2 * n + i)) (3 * 2 ^ 28) := by
    rw [← hsf, hone, hs]
    obtain ⟨q1, q2, q3⟩ := Rss.side (p70 _ (by norm_num))
    refine ((q1.add (q2.add q3)).congr fun i _ => by rw [← add_assoc]).mono fun i hi => ?_
    have := hv i (by omega); have := hv (n + i) (by omega); have := hv (2 * n + i) (by omega); omega
  clear hsf
  let zf : ℕ → ℕ := fun i => Mf i + J.b * fF ρ YS r (x i) (y i) (z i) + 262144 * ((∑ c ∈ range 8, v c i) + (∑ c ∈ range 8, v c (n + i)) + ∑ c ∈ range 8, v c (2 * n + i))
  have p90 : ∀ a < 2 ^ 90, a < 2 ^ W := fun a ha => ha.trans_le (P 90 (by norm_num))
  clear ha
  have RZ : Rep W n Zf zf (2 ^ 48 + (2 ^ 60 * 1048575 + 262144 * (3 * 2 ^ 28))) := by
    rw [← hZf, hone]
    refine ((rM.add (((Rf.side (p70 _ (by norm_num))).1.mul J.b).add (Rsf.mul 262144))).congr fun i hi => ?_).mono fun i hi => ?_
    · obtain ⟨h1, h2, h3⟩ := cc i hi
      show _ = Mf i + _ + _
      rw [h1, h2, h3, ← add_assoc]
    · have h1 := rM.le i hi
      have h2 := Rf.le i (by omega)
      have h3 := Rsf.le i hi
      obtain ⟨k1, k2, k3⟩ := cc i hi
      rw [k1, k2, k3] at h2
      have h4 := Nat.mul_le_mul Jb h2
      show Mf i + _ + 262144 * _ ≤ _
      omega
  clear hZf
  have hz' : ∀ i < n, zf i < 2 ^ 49 := RZ.below (by omega) (p90 _ (by norm_num)) (t := 49) (by have := O1.cst (2 ^ W - 2 ^ 49); rwa [show 2 ^ W - 2 ^ 49 = Nat.sub (pw (Nat.mul 50 g)) 562949953421312 by rw [pw_eq, hW]; rfl] at this ⊢) (by omega) (beq_iff.mp t6)
  clear t6
  have RZ := RZ.mono (c := 562949953421311) fun i hi => by have := hz' i hi; omega
  refine ⟨hk, fun i hi => ⟨c1 i hi, c2 i hi⟩, fun j hj => ⟨c3 j hj, c4 j hj⟩, v, fun _ _ => rfl, fun i hi L hL r' hr i0 i1 i2 him => ?_⟩
  rw [hone] at hC
  clear hone
  rw [hs] at hC
  clear hs
  rw [hW] at hC O1 ON RZ
  exact core_ok (H := 0) (V := ⟨AU, AL, NU, NL, QU, QL, XU, XL⟩) (by omega) (by omega) hB hT F (fun j hj => (hv j hj).le) hR hn rfl RZ (fun i _ => Nat.le_add_left _ _) O1 ON hC i hi L hL r' hr i0 i1 i2 him
end simd

section res
variable {ρ : ℕ → Cut.Row} {g m nf r RR K S FL0 EN0 CC WL YS : ℕ} {J : Jn.Jc} {B : List (List ℕ)} {T0 : List T8} {k : ℕ → ℕ → Bool} {l : List ℕ}

/-- the load of the edge `u v` of a known face; `D`: the darts of the known faces -/
def eL (ρ : ℕ → Cut.Row) (YS r K D u v : ℕ) : ℕ :=
  if an (bit D (Nat.add (Nat.mul 32 u) v)) (bit D (Nat.add (Nat.mul 32 v) u)) = true then Jn.ya YS u + Jn.ya YS v + rsum ρ r (fun R => u ∈ R.marks ∨ v ∈ R.marks) else K
theorem fE_el {S FL0 nf u v e : ℕ} (hu : u < 32) (hv : v < 32) (h : Dt S FL0 nf u v) (hf : e >>> 107 &&& 1 = if Dt S FL0 nf v u then 1 else 0) :
    fE ρ YS r K e u v = eL ρ YS r K (drt S FL0 58 nf) u v := by
  have c : an (bit (drt S FL0 58 nf) (Nat.add (Nat.mul 32 u) v)) (bit (drt S FL0 58 nf) (Nat.add (Nat.mul 32 v) u)) = true ↔ Dt S FL0 nf v u := by
    rw [an_iff, drt_dt hv, drt_dt hu]; exact and_iff_right h
  unfold fE eL
  rw [hf]
  by_cases d : Dt S FL0 nf v u
  · rw [if_pos (by rw [if_pos d]), if_pos (c.mpr d)]
  · rw [if_neg (by rw [if_neg d]; norm_num), if_neg fun h => d (c.mp h)]

/-- **The check of the known faces is right**: order and codes of the faces, the numbers of the faces at the vertices, the sum of the bounds, and the inequality of each face. -/
theorem facesT_ok {VT : ℕ} (hVT : VT = packSum 64 32 (vx ρ WL YS r)) (am : ∀ i < r, Nat.land (Nat.shiftRight RR (Nat.add (Nat.mul 32 i) 10)) 65535 = (ρ i).amt % 65536) (g3 : 3 ≤ g) (sl : Small (m + 1) l) (hBl : B.flatten = l) (hB : ∀ L ∈ B, L.length ≤ g) (hR : T0.length = B.length) (JS : J.S ≤ 1048576) (Jq : J.q ≤ 1048576) (Jb : J.b ≤ 2 ^ 60)
    (r8 : r ≤ 8) (hK : K ≤ 262144)
    (h : facesT g J (core (tabs m B) T0) Q S FL0 nf EN0 CC VT r RR K k = true) :
    (∀ i < nf, (fc3 S FL0 i).1 < (fc3 S FL0 i).2.1 ∧ (fc3 S FL0 i).1 < (fc3 S FL0 i).2.2) ∧ (∀ i < nf, ∀ j < nf, cd FL0 58 i = cd FL0 58 j → i = j)
    ∧ k (cnt S FL0 58 nf) (∑ i ∈ range nf, fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655) = true
    ∧ ∃ EM, ∀ i < nf, NN (ef (drt S FL0 58 nf) EM CC (fc3 S FL0 i).1 (fc3 S FL0 i).2.1) ∧ ((fc3 S FL0 i).2.1 < (fc3 S FL0 i).2.2 → NN (ef (drt S FL0 58 nf) EM CC (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2))
      ∧ ∀ r' ∈ l, ∀ i0 i1 i2, i0 + i1 + i2 = m →
        ndv4 r' i0 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef (drt S FL0 58 nf) EM CC) K (fF ρ YS r (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2)
            (eL ρ YS r K (drt S FL0 58 nf) (fc3 S FL0 i).1 (fc3 S FL0 i).2.1) (fc3 S FL0 i).1 (fc3 S FL0 i).2.1)
          + ndv4 r' i1 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef (drt S FL0 58 nf) EM CC) K (fF ρ YS r (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2)
            (eL ρ YS r K (drt S FL0 58 nf) (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2) (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2)
          + ndv4 r' i2 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef (drt S FL0 58 nf) EM CC) K (fF ρ YS r (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2)
            (eL ρ YS r K (drt S FL0 58 nf) (fc3 S FL0 i).2.2 (fc3 S FL0 i).1) (fc3 S FL0 i).2.2 (fc3 S FL0 i).1)
          ≤ (fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) + J.b * fF ρ YS r (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2 - 70368744177664 := by
  unfold facesT at h
  obtain ⟨h80, h⟩ := an_iff.mp h
  have h80 : nf ≤ 80 := ble_iff.mp h80
  obtain ⟨nc, hnc, h⟩ := Jn.force_ex h
  obtain ⟨du, hdu, h⟩ := Jn.force_ex h
  obtain ⟨FL, hFL, h⟩ := Jn.force_ex h
  rw [loop1_ok] at h
  obtain ⟨T, hT, h⟩ := Jn.force_ex h
  obtain ⟨Tt, hTt, h⟩ := Jn.force_ex h
  obtain ⟨Bt, hBt, h⟩ := Jn.force_ex h
  obtain ⟨B7, hB7, h⟩ := Jn.force_ex h
  obtain ⟨R0, hR0, h⟩ := Jn.force_ex h
  obtain ⟨RK, hRK, h⟩ := Jn.force_ex h
  obtain ⟨EN, hEN, h⟩ := Jn.force_ex h
  obtain ⟨hS, h⟩ := an_iff.mp h
  obtain ⟨hC, h⟩ := an_iff.mp h
  obtain ⟨h2, h⟩ := an_iff.mp h
  obtain ⟨h3, h⟩ := an_iff.mp h
  rw [loop2_ok] at h
  have hS : S &&& 248 = 0 := beq_iff.mp hS
  have hC : CC < 2 ^ 80 := blt_iff.mp hC
  have hnc : nc = (nf + 3) / 4 := by rw [← hnc]; exact Nat.shiftRight_eq_div_pow (nf + 3) 2
  have hdu : du = 4 * nc - nf := hdu.symm
  have hn : 4 * nc = nf + du := by omega
  have hFL : FL = FL0 % 2 ^ (58 * nf) := by rw [← hFL, pw_eq]; rfl
  -- the darts
  have t0 : T = ∑ i ∈ range nf, ds3 (fc3 S FL0 i) := by rw [← hT]; exact T_eq hFL hS hn
  have rT := T_rep S FL0 nf
  rw [← t0] at rT
  have c1 : ∀ p < 1024, cn S FL0 nf p ≤ 1 := by
    have q := rT.and (ob_rep.cst 254) (by omega) (by norm_num)
    have z : packSum 8 1024 (fun p => cn S FL0 nf p &&& 254) = packSum 8 1024 fun _ => 0 := by
      rw [← q.eq]; exact (beq_iff.mp h2).trans (by simp [packSum])
    intro p hp
    have := packSum_injective _ _ _ _ (q.lt (by norm_num)) (fun _ _ => by norm_num) z p hp
    have l := rT.le p hp
    have k : ∀ a ≤ 240, a &&& 254 = 0 → a ≤ 1 := by decide +kernel
    exact k _ (by omega) this
  have rT1 := rT.mono c1
  have hBt' : Bt = T &&& tr Q T := by rw [← hBt, ← hTt]; rfl
  obtain ⟨ka, rk, sy, kn⟩ := rk_ok rT1 (R0 := R0) (RK := RK) (Y := (Bt &&& Q.ut) * Q.ob) (by rw [← hR0, ← hB7, hBt']; rfl) (by rw [← hRK]; rfl) (by rw [← hBt']; exact beq_iff.mp h3)
  have hE : EN = CC ||| ((EN0 &&& Q.r107 ||| Q.r1) <<< 117) := by rw [← hEN]; rfl
  have le127 := rk.le
  have pl : ∀ i, p0 (gf S FL0 nf i) < 1024 ∧ p1 (gf S FL0 nf i) < 1024 ∧ p2 (gf S FL0 nf i) < 1024 := fun i => by have := gf_lt S FL0 nf i; unfold p0 p1 p2; omega
  -- the records of the sides and the data of the vertices
  have rr : ∀ {q q' : ℕ → ℕ}, (∀ i, q i = 8 * q' i) → (∀ i, q' i < 1024) → Rep (50 * g) (4 * nc) (packSum (50 * g) (4 * nc) fun i => ge RK EN (q i)) (fun i => rec1 ka EN (q' i)) (2 ^ 108 - 1) := fun {q q'} hq hl =>
    ⟨packSum_congr _ _ fun i _ => by rw [hq, ge_eq rk EN (hl i)], fun i _ => Nat.le_sub_one_of_lt rec_lt⟩
  have vv : ∀ {q q' : ℕ → ℕ}, (∀ i, q i = 8 * q' i) → (∀ i, q' i < 32) → Rep (50 * g) (4 * nc) (packSum (50 * g) (4 * nc) fun i => vt VT (q i)) (fun i => vx ρ WL YS r (q' i)) (2 ^ 64 - 1) := fun {q q'} hq hl =>
    ⟨packSum_congr _ _ fun i _ => by rw [hq, vt_eq hVT r8 (hl i)], fun i _ => Nat.le_sub_one_of_lt (vx_lt r8 (hl i))⟩
  have code := gf_code (nf := nf) hFL hS
  have gl := gf_lt S FL0 nf
  let Mf : ℕ → ℕ := fun i => if i < nf then fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 else 0
  have Mle : ∀ i, Mf i ≤ 2 ^ 48 := fun i => by
    show (if i < nf then _ else 0) ≤ _
    split_ifs
    · exact (fd_lt 48 FL0 _).le
    · exact Nat.zero_le _
  have rM : Rep (50 * g) (4 * nc) (packSum (50 * g) (4 * nc) (bnd FL)) Mf (2 ^ 48) := ⟨packSum_congr _ _ fun i _ => bnd_eq hFL, fun i _ => Mle i⟩
  obtain ⟨k0, ord, ps, v, hv, hc⟩ := simd_ok am g3 hB (fun L hL r hr i hi c => tf_le sl (hBl ▸ List.mem_flatten.mpr ⟨L, hL, hr⟩) hi c) hR JS Jq Jb r8 hK (by omega)
    (rr (fun i => (code i).2.2.2.1) fun i => (pl i).1) (rr (fun i => (code i).2.2.2.2.1) fun i => (pl i).2.1) (rr (fun i => (code i).2.2.2.2.2) fun i => (pl i).2.2)
    (fun i _ => (gl i).1) (fun i _ => (gl i).2.1) (fun i _ => (gl i).2.2)
    (vv (fun i => (code i).1) fun i => (gl i).1) (vv (fun i => (code i).2.1) fun i => (gl i).2.1) (vv (fun i => (code i).2.2.1) fun i => (gl i).2.2) rM h
  clear h
  have gi : ∀ i < nf, gf S FL0 nf i = fc3 S FL0 i := fun i hi => if_pos hi
  have ord : ∀ i < nf, (fc3 S FL0 i).1 < (fc3 S FL0 i).2.1 ∧ (fc3 S FL0 i).1 < (fc3 S FL0 i).2.2 := fun i hi => by have := ord i hi; rwa [gi i hi] at this
  refine ⟨ord, fun i hi j hj e => cd_inj c1 hi hj (by unfold p0 fc3 fac; rw [e]), ?_, EMt ka EN, fun i hi => ?_⟩
  · -- the numbers for the end
    have a : Nat.mod T 115792089237316195423570985008687907853269984665640564039457584007913129639935 = cnt S FL0 58 nf := by rw [t0]; exact cnt_mod h80
    have b : Nat.mod (packSum (Nat.mul 50 g) (4 * nc) (bnd FL)) (Nat.sub (pw (Nat.mul 50 g)) 1) = ∑ i ∈ range nf, fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 := by
      have s : ∑ i ∈ range (4 * nc), bnd FL i = ∑ i ∈ range nf, fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 := by
        rw [hn, sum_range_add, sum_congr rfl fun i hi => (bnd_eq (i := i) hFL).trans (if_pos (mem_range.mp hi)), sum_eq_zero fun i (_ : i ∈ range du) => (bnd_eq (i := nf + i) hFL).trans (if_neg (by omega)), add_zero]
      have b : ∑ i ∈ range nf, fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 ≤ 80 * 2 ^ 48 := by
        refine (sum_le_sum fun i _ => (fd_lt 48 FL0 _).le).trans ?_
        rw [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h80
      have w : 2 ^ 150 ≤ 2 ^ (50 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pw_eq]
      show packSum (50 * g) _ _ % (2 ^ (50 * g) - 1) = _
      rw [pack_mod, s]
      exact Nat.mod_eq_of_lt (by omega)
    rw [a, b] at k0; exact k0
  · -- one face
    have hx := (gl i).1; have hy := (gl i).2.1; have hz := (gl i).2.2
    obtain ⟨xy, xz⟩ := ord i hi
    have hin : i < 4 * nc := by omega
    have ps0 := ps i (by omega)
    have ps1 := ps (4 * nc + i) (by omega)
    have v0 := fun c => hv c i
    have v1 := fun c => hv c (4 * nc + i)
    have v2 := fun c => hv c (2 * (4 * nc) + i)
    have hc := hc i hi
    clear ps hv
    unfold eks at ps0 ps1 v0 v1 v2
    simp only [cat3_0 hin] at ps0 v0
    simp only [cat3_1 hin] at ps1 v1
    simp only [cat3_2 hin] at v2
    simp only [gi i hi] at ps0 ps1 v0 v1 v2 hc hx hy hz
    have d0 : Dt S FL0 nf (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 := ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    have d1 : Dt S FL0 nf (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2 := ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have d2 : Dt S FL0 nf (fc3 S FL0 i).2.2 (fc3 S FL0 i).1 := ⟨i, hi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    have mf : Mf i = fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 := if_pos hi
    rw [mf] at hc
    generalize fc3 S FL0 i = f at *
    obtain ⟨x, y, z⟩ := f
    dsimp only at *
    have E0 := er_eq (EN := EN) hC hE sy kn hx hy d0
    have E1 := er_eq (EN := EN) hC hE sy kn hy hz d1
    have E2 := er_eq (EN := EN) hC hE sy kn hz hx d2
    have G0 := flag_eq (EN := EN) hC hE le127 kn hx hy d0
    have G1 := flag_eq (EN := EN) hC hE le127 kn hy hz d1
    have G2 := flag_eq (EN := EN) hC hE le127 kn hz hx d2
    have q0 : rec1 ka EN (p0 (x, y, z)) = flp true (rec1 ka EN (32 * y + x)) := by unfold flp p0; simp
    have q1 : rec1 ka EN (p1 (x, y, z)) ^^^ (if y < z then 0 else 2 ^ 106) = flp (Nat.blt y z) (rec1 ka EN (32 * z + y)) := by unfold flp p1; simp only [blt_iff]
    have q2 : rec1 ka EN (p2 (x, y, z)) ^^^ 2 ^ 106 = flp false (rec1 ka EN (32 * x + z)) := by unfold flp p2; simp
    rw [q0] at ps0 v0
    rw [q1] at ps1 v1
    rw [q2] at v2
    refine ⟨dart_nn xy E0 ps0, fun yz => dart_nn yz E1 (by rw [blt_iff.mpr yz] at ps1; exact ps1), fun r' hr' i0 i1 i2 him => ?_⟩
    refine face_val sl xy xz hr' him ?_
    obtain ⟨L, hL, hrL⟩ := List.mem_flatten.mp (hBl.symm ▸ hr')
    have hc := hc L hL r' hrL i0 i1 i2 him
    have f1 : fF ρ YS r y z x = fF ρ YS r x y z := fF_rot _ _ _
    have f2 : fF ρ YS r z x y = fF ρ YS r x y z := (fF_rot _ _ _).trans (fF_rot _ _ _)
    have e0 := fE_el (ρ := ρ) (YS := YS) (r := r) (K := K) hx hy d0 (((flp_ok true _).2.2.2.2.2).trans G0)
    have e1 := fE_el (ρ := ρ) (YS := YS) (r := r) (K := K) hy hz d1 (((flp_ok (Nat.blt y z) _).2.2.2.2.2).trans G1)
    have e2 := fE_el (ρ := ρ) (YS := YS) (r := r) (K := K) hz hx d2 (((flp_ok false _).2.2.2.2.2).trans G2)
    rw [e0] at v0
    rw [f1, e1] at v1
    rw [f2, e2] at v2
    unfold cval at hc
    simp only [v0, v1, v2] at hc
    rw [(side_sum _ _ _ _ _ _ _ _ _ _ _).1, (side_sum _ _ _ _ _ _ _ _ _ _ _).1, (side_sum _ _ _ _ _ _ _ _ _ _ _).1, (side_sum _ _ _ _ _ _ _ _ true 0 0).2, (side_sum _ _ _ _ _ _ _ _ (Nat.blt y z) 0 0).2, (side_sum _ _ _ _ _ _ _ _ false 0 0).2] at hc
    rw [E0, E1, E2]; exact hc
end res
end Tammes.Big.C.Slg
