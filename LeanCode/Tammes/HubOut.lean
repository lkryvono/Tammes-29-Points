import Tammes.HubPrice
import Tammes.StarGate

/-! # A word of degree 8 whose price in the table of the hub is above the budget does not occur (worker E)

`cov_out`: the table `HT` (40 bits for each word of 8 letters, `covD`) and the budget `B`. The test for a word `x` is only `B < f40 HT (cod x)`; the row behind it is found in the proof. -/

namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
variable {nv : ℕ} {c0 : ℝ} {P : Pm} {T : Atlas nv}

theorem Turn.trans {z x w : List ℕ} (s : Turn z x) (t : Turn x w) : Turn z w := by
  obtain ⟨j, hj⟩ := t
  obtain ⟨k, hk⟩ := s
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact ⟨j + k, .inl (List.rotate_rotate ..)⟩
  · exact ⟨w.length - j % w.length + k, .inr (by rw [List.reverse_rotate, List.rotate_rotate])⟩
  · exact ⟨j + k, .inr (List.rotate_rotate ..)⟩
  · exact ⟨w.length - j % w.length + k, .inl (by rw [List.reverse_rotate, List.reverse_reverse, List.length_reverse, List.rotate_rotate])⟩

theorem cov_out {m : ℕ} {l : List ℕ} (G : StarK.Good c0 m l P.L) (Ba : StarK.base P = true) {HT : ℕ} {W : List (List Rw)} (hW : ∀ l ∈ W, ∀ r ∈ l, RwJ c0 nv P r)
    (k : covD HT 16384 8 W = true) {B : ℕ} (h1 : c0 < 1) (e0 : P.e = 0) (hB : bud P nv 0 0 B = true) (n2 : 2 ≤ nv) (I : Geo c0 T) (r : T.Regular) (h4 : ∀ v, 4 ≤ (T.nbr v).card)
    {x : List ℕ} (x8 : x.length = 8) (x4 : ∀ a ∈ x, a < 4) (sB : B < f40 HT (cod x)) {v u : Fin nv} (e : T.edge v u) (t : Turn (wd T v u) x) : False := by
  rcases covD_ok (Q := fun z s => ∃ l ∈ W, ∃ r ∈ l, Turn z r.w ∧ s = r.s) (by norm_num) (fun l' hl r hr z t => ⟨l', hl, r, hr, t, rfl⟩)
      (show covD HT (4 ^ (8 - 1)) 8 W = true from k) x8 x4 with h | ⟨s, hs, l', hl, q, hq, t', rfl⟩
  · omega
  · have t := t.trans t'
    have q0 : 0 < q.w.length := by
      have := t'.perm.length_eq
      omega
    obtain ⟨u', e', w⟩ := turn_low r h4 e t q0
    exact row_out G Ba (hW l' hl q hq) h1 e0 hB n2 I h4 (sB.trans_le hs) e' w
end Tammes.Star
#print axioms Tammes.Star.cov_out
