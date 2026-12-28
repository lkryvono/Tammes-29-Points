import N29.Flip
import Tammes.CertIso
import Tammes.GenBlocks

/-! # The list of the triangulations of 29 points with `Good29` in the place of `SOut c0` (worker F)

Two triangulations of the list lead to the neighbourhood of the reference and are not excluded (numbers 22 and 26018). `good_iso`: the result of a tree of boxes in its own numbering gives the result for the
triangulation of the list, which may have another numbering or be the mirror image. `goodB`: all triangulations of the list except the first. -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Tammes.CertK
open Hull27 FaceK
variable {N : ℕ} [NeZero N]
/-- what the test `isoOK` of the kernel says: a permutation maps the triples to triples, all with the same or all with the opposite orientation -/
theorem isoOK_perm {F G p q s : ℕ} (h : isoOK N (2 * N - 4) F G p q s = true) : (triples N F).length = (triples N G).length ∧
    ∃ P : Equiv.Perm (Fin N), (MapsT (triples N F) (triples N G) P ∧ MapsT (triples N G) (triples N F) P.symm) ∨ (MapsR (triples N F) (triples N G) P ∧ MapsR (triples N G) (triples N F) P.symm) := by
  obtain ⟨h0, h⟩ := and2_iff.mp h
  obtain ⟨lF, lG⟩ := and2_iff.mp h0
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  obtain ⟨h2, h3⟩ := and2_iff.mp h2
  have h1 : ∀ i < N, pm q i < N ∧ pm p i < N ∧ pm p (pm q i) = i ∧ pm q (pm p i) = i := fun i hi => by
    have := all_iff.mp h1 i hi
    simp only [and2_iff, beq_iff] at this
    exact ⟨by simpa using this.1, by simpa using this.2.1, this.2.2.1, this.2.2.2⟩
  let P : Equiv.Perm (Fin N) := ⟨fun i => ⟨pm p i, (h1 i i.2).2.1⟩, fun i => ⟨pm q i, (h1 i i.2).1⟩, fun i => Fin.ext (h1 i i.2).2.2.2, fun i => Fin.ext (h1 i i.2).2.2.1⟩
  have a := autF_maps (labOK_sound _ lF) (P := P) (fun i => rfl) h2
  have b := autF_maps (labOK_sound _ lG) (P := P.symm) (fun i => rfl) h3
  refine ⟨by unfold triples; rw [List.length_map, List.length_map, Blk.dec_len, Blk.dec_len], P, ?_⟩
  by_cases c : s = 1
  · rw [if_pos c] at a b; exact Or.inr ⟨a, b⟩
  · rw [if_neg c] at a b; exact Or.inl ⟨a, b⟩
end Tammes.CertK

namespace N29
open Tammes Tammes.CertK Tammes.Gen Hull27
theorem Good29.of_iso {F G p q s : ℕ} (S : Good29 (triples 29 F)) (h : isoOK 29 (2 * 29 - 4) F G p q s = true) : Good29 (triples 29 G) := fun c X H Y T R g σ sp r m sh => by
  obtain ⟨len, P, h⟩ := isoOK_perm h
  rcases Shows.iso r sh len h with k | k
  · exact S c X H Y T R g _ sp r m k
  · exact S c X H Y T.flip _ _ _ sp r.flip (m.flip r) k
/-- the triangulation number `i` of a block -/
theorem good_iso {H i F p q s : ℕ} (h : isoOK 29 (2 * 29 - 4) F (hcode 29 H i) p q s = true) (S : Good29 (triples 29 F)) : Good29 (mapOf 29 (hullAt (24 * fc 29) H i)) := by
  rw [← triples_conv]; exact S.of_iso h

/-- every configuration with a triangulation of the block `b` and a number from 1 to `n - 1` agrees with the reference -/
def GoodB (HB : ℕ → ℕ) (n b : ℕ) : Prop := ∀ i < 128, 1 ≤ 128 * b + i → 128 * b + i < n → Good29 (mapOf 29 (hullAt (24 * fc 29) (HB b) i))
/-- **all triangulations of the list except the first** -/
theorem goodB {HB : ℕ → ℕ} {n B : ℕ} (hB : n ≤ 128 * B) (h : ∀ b < B, GoodB HB n b) : ∀ l ∈ mapsB 29 HB 1 (n - 1), Good29 l := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := mem_mapsB.mp hl
  rw [hullB_eq]
  exact h _ (by omega) _ (Nat.mod_lt _ (by norm_num)) (by omega) (by omega)
end N29
end
#print axioms N29.good_iso
#print axioms N29.goodB
