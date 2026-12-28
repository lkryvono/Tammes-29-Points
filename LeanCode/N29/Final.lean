import N29.Main
import N29.Loc
import N29.None
import N29.Cases
import Tammes.MainExc

/-! # 29 points: the last step

Open are: the five searches (degrees 4 to 7; one vertex of degree 8; one of
degree 9; two of degree 8; one of degree 3), the exclusion of the triangulations that they leave, and `near`: the triangulation of the best configuration leads to its neighbourhood.
"No 30 points" (N29/None.lean), existence (N29/Ref.lean), local uniqueness (N29/Loc.lean) and the cases of the degrees (N29/Cases.lean) are proved. -/

namespace N29
open Tammes Hull27

/-- The five cases of the degrees. `op`: the degrees of the three neighbours of a vertex of degree 3 that remain possible. -/
def Cases29 (op : List (ℕ × ℕ × ℕ)) : Prop := ∀ {T : Atlas 29} {Y : Fin 29 → V} {R g : Fin 29 → Fin 29 → ℝ}, IsHull T c0 Y R g → Sep c0 Y →
  (Clique T ∧ (Others T ∅ ∨ (∃ a, (T.nbr a).card = 8 ∧ Others T {a}) ∨ (∃ a, (T.nbr a).card = 9 ∧ Others T {a}) ∨
    ∃ a b, a ≠ b ∧ (T.nbr a).card = 8 ∧ (T.nbr b).card = 8 ∧ Others T {a, b})) ∨ OneThree op T

theorem cases29 : Cases29 openTriples := fun H s => cases H s

theorem tammes29_rest {L L8 L9 L88 L3 : List (List (Triple 29))} (none : SNone 30 c0)
    (search : SSearchD c0 4 7 (faces :: L)) (search8 : SSearch8 c0 L8) (search9 : SSearchP c0 OneNine L9) (search88 : SSearchP c0 TwoEight L88)
    (search3 : SSearchP c0 (OneThree openTriples) L3) (near : ∀ c : ℝ, c ≤ 780281415948817 / 10 ^ 15 → SNear c0 c edges faces prod (1303 / 1000000)) (out : ∀ l ∈ L, SOut c0 l)
    (out8 : ∀ l ∈ L8, SOut c0 l) (out9 : ∀ l ∈ L9, SOut c0 l) (out88 : ∀ l ∈ L88, SOut c0 l) (out3 : ∀ l ∈ L3, SOut c0 l) : Tammes29 :=
  Rest29.tammes29 (left := L ++ (L8 ++ (L9 ++ (L88 ++ L3)))) (del := (1303 / 1000000))
    { none := none
      search := five_searches search search8 search9 search88 search3 cases29
      out := fun l hl => by
        rcases List.mem_append.mp hl with h | h
        · exact out l h
        rcases List.mem_append.mp h with h | h
        · exact out8 l h
        rcases List.mem_append.mp h with h | h
        · exact out9 l h
        rcases List.mem_append.mp h with h | h
        · exact out88 l h
        · exact out3 l h
      near := near
      unique := local_unique }

end N29
#print axioms N29.tammes29_rest
