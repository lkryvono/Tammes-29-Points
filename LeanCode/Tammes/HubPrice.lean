import Tammes.JointCuts8H
import Tammes.StarFlip
import Tammes.StarHub

/-! # Prices of the stars of a hub of degree 8 or 9 with their second rings (worker E)

`HubO`: the price of a star of degree 8 with its second ring, if its neighbours have degrees at most 7. `hub_cov`: a table of such prices, 40 bits for each word, from accepted rows.
`row_out`: a row with a price above the budget excludes its word at any vertex, of any degree and with neighbours of any degree. -/

noncomputable section
namespace Tammes.Star
open Hull27 Hull27.Atlas Finset
open StarK (Vl Pm Rw f40 cod covD bud)
open scoped Classical
variable {nv : ℕ} {c0 : ℝ} {P : Pm} {T : Atlas nv} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → Tammes.V}

/-! ## Words up to a turn -/
theorem Turn.rev {z x : List ℕ} (t : Turn z x) : Turn z.reverse x := by
  obtain ⟨k, rfl | rfl⟩ := t
  · exact ⟨x.length - k % x.length, .inr (by rw [List.reverse_rotate])⟩
  · exact ⟨x.length - k % x.length, .inl (by rw [List.reverse_rotate, List.reverse_reverse, List.length_reverse])⟩
theorem Turn.of_imgs {z x : List ℕ} (h : z ∈ Wide.imgs x) : Turn z x := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
  have hk := List.mem_range.mp hk
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨k, .inl (List.rotate_eq_drop_append_take hk.le).symm⟩
  · exact ⟨k, .inr ((List.mem_singleton.mp h).trans (List.rotate_eq_drop_append_take (by rw [List.length_reverse]; exact hk.le)).symm)⟩
theorem Turn.low {z x : List ℕ} (t : Turn z x) : Turn (z.map (· - 4)) (x.map (· - 4)) := by
  obtain ⟨k, rfl | rfl⟩ := t
  · exact ⟨k, .inl (List.map_rotate ..)⟩
  · exact ⟨k, .inr (by rw [List.map_rotate, List.map_reverse])⟩

/-- **An accepted row is a price for all turns of its word, in both directions** -/
theorem row_turn {m : ℕ} {l : List ℕ} (G : StarK.Good c0 m l P.L) (B : StarK.base P = true) {r : Rw} (h : RwJ c0 nv P r) (H : Hyp T c0 Y R g P.q P.e (mark T)) (h4 : ∀ v, 4 ≤ (T.nbr v).card)
    {v u : Fin nv} (e : T.edge v u) (t : Turn (wd T v u) r.w) : (r.s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v := by
  obtain ⟨k, hk⟩ := t
  exact turn_j H h4 (fun v => ⟨fun _ _ k => pcI_rot H k, fun _ _ k => pcI_pos G B H k⟩) (fun T' R' g' H' v' u' e' w => h T' _ R' g' H' v' u' e' w) e hk

/-! ## The table for a hub of degree 8 -/
/-- **A price of the star of a vertex of degree 8 with its second ring**: `RH` for all stars whose neighbours have degrees at most 7 with the code `WH` -/
def HubO (c0 : ℝ) (nv : ℕ) (P : Pm) (WH RH : ℕ) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  (∀ v, 4 ≤ (T.nbr v).card) → ∀ v u, T.edge v u → (T.nbr v).card = 8 → (∀ z, T.edge v z → (T.nbr z).card ≤ 7) → cod (wd T v u) = WH →
    (RH : ℝ) ≤ Rs T (pcI T c0 R g P fun y => y = v ∨ T.edge v y) v
theorem HubO.one {WH RH : ℕ} (h : HubO c0 nv P WH RH) : Big.C.HubJ c0 nv P WH RH := fun T Y R g H reg rg v u e v8 hw =>
  h T Y R g H (fun v => (reg v).1) v u e v8 (fun z hz => (rg z v v8 (H.r.ne hz).symm).2) hw

/-- **The table of the prices of the hub**: `HT` has 40 bits for each word of 8 letters, and each entry is at most the bound of a row (or 0) -/
theorem hub_cov {m : ℕ} {l : List ℕ} (G : StarK.Good c0 m l P.L) (B : StarK.base P = true) {HT : ℕ} {W : List (List Rw)} (hW : ∀ l ∈ W, ∀ r ∈ l, RwJ c0 nv P r)
    (k : covD HT 16384 8 W = true) (WH : ℕ) : HubO c0 nv P WH (f40 HT WH) := by
  intro T Y R g H h4 v u e v8 n7 hw
  subst hw
  have z4 : ∀ a ∈ wd T v u, a < 4 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    have := n7 _ (lk_edge H.r e i)
    unfold cd; omega
  have C : Cost T (pcI T c0 R g P (IR T v)) := ⟨fun _ _ k => pcI_rot H k, fun _ _ k => pcI_pos G B H k⟩
  rcases covD_ok (Q := fun z s => z = wd T v u → (s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v) (by norm_num) (fun l' hl r hr z t hz => row_turn G B (hW l' hl r hr) H h4 e (hz ▸ t))
      (show covD HT (4 ^ (8 - 1)) 8 W = true from k) (by rw [wd_len, v8]) z4 with h | ⟨s, hs, h⟩
  · rw [h, Nat.cast_zero]
    rw [Rs_eq H.r C]; exact add_nonneg (st_nonneg C v) (sum_nonneg fun x hx => sum_nonneg fun b hb => by
      split_ifs
      · exact C.pos _ _ (mem_nbr.mp hb)
      · exact le_rfl)
  · exact (Nat.cast_le.mpr hs).trans (h rfl)

/-! ## A price above the budget -/
/-- **A word whose price is above the budget does not occur**: at no vertex `v`, of any degree -/
theorem row_out {m : ℕ} {l : List ℕ} (G : StarK.Good c0 m l P.L) (Ba : StarK.base P = true) {r : Rw} (h : RwJ c0 nv P r) {B : ℕ} (h1 : c0 < 1) (e0 : P.e = 0) (hB : bud P nv 0 0 B = true) (n2 : 2 ≤ nv)
    (I : Geo c0 T) (h4 : ∀ v, 4 ≤ (T.nbr v).card) (sB : B < r.s) {v u : Fin nv} (e : T.edge v u) (w : T.word v u ∈ Wide.imgs (r.w.map (· + 4))) : False := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have rg := H.sphere.toRegular
  have hy : Hyp T c0 Y R g P.q P.e (mark T) :=
    ⟨rg, H.toMetric, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold mark; split_ifs <;> norm_num, fun v => by unfold mark; split_ifs <;> norm_num⟩
  have t : Turn (wd T v (T.turn v u)) r.w := by
    have t := (Turn.of_imgs w).low.rev
    rw [word_low rg h4 e, ← List.map_reverse, List.reverse_reverse, List.map_map, List.map_map] at t
    have i : ((· - 4) ∘ (· + 4) : ℕ → ℕ) = id := funext fun x => by simp
    rwa [i, List.map_id, List.map_id] at t
  have k := row_turn G Ba h hy h4 (rg.rev (rg.corner e).c.edge) t
  have b := bud_ok8 hy e0 H.degsum n2 hB
  have a := Cut.loads hy e0 (fun x u k => pcI_pos G Ba hy k) I.clique (L := [(1, Cut.Patch.ring v)]) (fun a ha => by rw [List.mem_singleton.mp ha]; trivial) (D := 1) (B := B) zero_le_one b (K := fun _ _ => False)
    (fun _ _ _ _ i => i) (F' := fun _ _ => 0) (E' := fun _ _ => 0) (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ i => i.elim)
    (fun x u _ _ => by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; split_ifs <;> norm_num) (fun _ _ _ i => i.elim)
  have z : ds T (fun _ _ => (0 : ℝ)) = 0 := by unfold ds; simp
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_false, z, Nat.cast_one, one_mul, add_zero] at a
  have a : Rs T (pcI T c0 R g P (IR T v)) v ≤ B := a
  have := Nat.cast_lt (α := ℝ).mpr sB
  linarith
end Tammes.Star
