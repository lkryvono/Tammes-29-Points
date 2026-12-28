import Tammes.LeastDistance
import N29.Proof

/-!
# The Tammes problem for 29 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 29`: the greatest possible least distance is the angle `38.7136511938…°`.
Twenty-eight of the points have the same places in all best configurations, up to orthogonal
transformations and relabelling; the last point can be moved in a small region
(`tammes_29_points`).

The definitions and the statement are the same as in `Showcase29.lean`. The proof uses the theorem
`N29.tammes29` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.

This file imports only those parts of Mathlib that the library uses. All of Mathlib and the
modules of the proof for 29 points together would be more files than Linux lets one process map by
default (`vm.max_map_count`).
-/

noncomputable section

namespace Tammes29

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-nine points on the unit sphere. The points have the labels `0, …, 28`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 29 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 29 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 29 → Point) (i j : Fin 29) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 29)` is the type of the permutations of the
labels `0, …, 28`. -/
def Congruent (Y Z : Fin 29 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 29)),
    ∀ i, Y i = U (Z (σ i))

/-! ## The free point -/

/-- The labels of the 28 points of the rigid core: all labels except 9. The point with the label 9
is called the free point. -/
def core : Set (Fin 29) :=
  {i | i ≠ 9}

/-- The places that are allowed for the free point: the points `y` of the unit sphere whose
distance from every point of the core of `Z` is at least the least distance of `Z`. -/
def freeRegion (Z : Fin 29 → Point) : Set Point :=
  {y | ‖y‖ = 1 ∧ ∀ i ∈ core, leastDistance Z ≤ angularDistance y (Z i)}

/-- The configuration `Z` with the free point at the place `y`; the points of the core remain
where they are. -/
def moveFreePoint (Z : Fin 29 → Point) (y : Point) : Fin 29 → Point :=
  fun i => if i = 9 then y else Z i

/-- `Z` is a configuration with the greatest possible least distance, and it is unique except for
the place of the free point:

* The free point can really be moved: all points `y` of the sphere at a (Euclidean) distance of at
  most `0.001` from `Z 9` belong to `freeRegion Z`.
* No configuration has a greater least distance than `Z`, and the configurations `Y` with the same
  least distance are exactly the congruent copies of the configurations that consist of the core
  of `Z` and of a point `y` of `freeRegion Z`. -/
def IsMaximizerWithFreePoint (Z : Fin 29 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y, ‖y‖ = 1 → ‖y - Z 9‖ ≤ 1 / 1000 → y ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔ ∃ y ∈ freeRegion Z, Congruent Y (moveFreePoint Z y))

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty-nine points with explicit decimal coordinates, which approximate one of the maximizers.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₈]` is the family with the entries
`x₀, …, x₂₈`. -/
def X₀ : Fin 29 → Point :=
  ![!₂[-0.590539174330, -0.429091672648, -0.683479202351],
    !₂[ 0.843212174410, -0.001860894623, -0.537577683687],
    !₂[ 0.531895076993, -0.752647810450, -0.388083625647],
    !₂[ 0.707963057639, -0.296967404027,  0.640779735918],
    !₂[-0.387483624964, -0.224034705408,  0.894239839840],
    !₂[-0.917853701092,  0.342815951300,  0.200054509884],
    !₂[-0.112038430983, -0.853413465358, -0.509050927834],
    !₂[ 0.949486591762,  0.311647990431,  0.036752443776],
    !₂[-0.963020845740, -0.191976868566, -0.189038971129],
    !₂[ 0.932458369847, -0.360859425916,  0.017374211657],
    !₂[ 0.603191018083,  0.709074833847, -0.365203334744],
    !₂[ 0.226251469303,  0.013470202969,  0.973975783205],
    !₂[-0.208400870842,  0.628525964316, -0.749349177095],
    !₂[ 0.136289684368, -0.613362532959,  0.777953420904],
    !₂[-0.725940432441,  0.219066247843, -0.651935938267],
    !₂[-0.635882480905, -0.763483817333, -0.112897879291],
    !₂[-0.629325421459,  0.736273142752, -0.248699363023],
    !₂[ 0.515116260717, -0.812862618739,  0.271863202734],
    !₂[ 0.083980836479,  0.628916631471,  0.772923728296],
    !₂[ 0.375455715772,  0.336178060714, -0.863722939946],
    !₂[ 0.443746000124,  0.857326019146,  0.260924480009],
    !₂[ 0.677193729028,  0.365215633049,  0.638769281307],
    !₂[-0.538317787083,  0.402835730932,  0.740227893283],
    !₂[-0.811030870163, -0.408448067078,  0.418806762295],
    !₂[ 0.011142399976,  0.973667060312, -0.227702223499],
    !₂[-0.133007972344, -0.951993218649,  0.275713240412],
    !₂[-0.337714212628,  0.882068963517,  0.328486611888],
    !₂[ 0.370247782701, -0.326676024414, -0.869597236931],
    !₂[-0.190981619753,  0.007872339490, -0.981562044492]]

/-- The 54 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. The label 9 of the free point does not occur: this point touches no other point. -/
def contacts : List (Fin 29 × Fin 29) :=
  [(0, 6), (0, 8), (0, 14), (0, 15), (0, 28), (1, 7), (1, 19), (1, 27), (2, 6), (2, 17), (2, 27),
   (3, 11), (3, 17), (3, 21), (4, 11), (4, 13), (4, 22), (4, 23), (5, 8), (5, 16), (5, 22),
   (6, 15), (7, 10), (7, 21), (8, 14), (8, 15), (8, 23), (10, 19), (10, 20), (10, 24), (11, 13),
   (11, 18), (11, 21), (12, 16), (12, 19), (12, 24), (12, 28), (13, 17), (13, 25), (14, 16),
   (14, 28), (15, 23), (15, 25), (16, 26), (17, 25), (18, 21), (18, 22), (18, 26), (19, 27),
   (20, 21), (20, 24), (22, 26), (24, 26), (27, 28)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (congruent_refl degrees_between dist_eq_iff greatest inner_moved
  least_congruent least_eq le_dist_iff mem_list_of_card room_of_table tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 29) (k : Fin 3) : X₀ i k = (N29.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N29.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 29, i < j → (i, j) ∉ contacts →
    tableInner N29.table i j + 10 ^ 14 < 780281415948617 * 10 ^ 9 := by
  decide +kernel

/-- The inner products of the free point with the other points are smaller than the cosine of the
least distance by more than `10⁻³` (integers with the unit `10⁻²⁴`). -/
theorem room : ∀ i : Fin 29, i ≠ 9 →
    tableInner N29.table 9 i + 10 ^ 14 + 10 ^ 21 ≤ 780281415948617 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 29 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 29 points on the unit sphere, and no such configuration has a greater
  least distance. A configuration `Y` has the same least distance exactly when it consists, up to
  an orthogonal transformation and a relabelling of the points, of the 28 points of the core of
  `X` and of a further point in the region `freeRegion X`.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 28` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `38.7136511938…` degrees, and its cosine is equal to `0.780281415948717`
  up to `10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 54 pairs. -/
theorem tammes_29_points :
    ∃ X : Fin 29 → Point,
      IsMaximizerWithFreePoint X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      38.7136511938 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 38.7136511939 ∧
      |Real.cos (leastDistance X) - 0.780281415948717| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, -, all⟩ := N29.tammes29
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 780281415948617) (by push_cast; exact lo) card far h
  have first : inner ℝ (X 0) (X 6) = c := (mem 0 6 (by decide)).mpr (by decide)
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 6) (by decide) first
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 38.7136511938) (d₂ := 38.7136511939)
    (r₁ := 0.6756806788008778) (r₂ := 0.6756806788019103) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  -- the region of the free point in terms of inner products
  have region : ∀ y, y ∈ freeRegion X ↔ ‖y‖ = 1 ∧ ∀ i, i ≠ 9 → inner ℝ y (X i) ≤ c := fun y =>
    and_congr_right fun hy => forall₂_congr fun i _ => by
      rw [least]; exact le_dist_iff h0 h1 hy (sep.1 i)
  have good : ∀ Y, Tammes.Sep c Y → ∃ y ∈ freeRegion X, Congruent Y (moveFreePoint X y) :=
    fun Y h => by
      obtain ⟨y, h1, h2, h3⟩ := (all Y).mp h
      exact ⟨y, (region y).mpr ⟨h1, h2⟩, h3⟩
  have same : ∀ Y, Tammes.OnSphere Y → (∃ y ∈ freeRegion X, Congruent Y (moveFreePoint X y)) →
      Tammes.LeastDistance.least Y = Tammes.LeastDistance.least X := by
    rintro Y - ⟨y, hy, k⟩
    obtain ⟨h1, h2⟩ := (region y).mp hy
    have s : Tammes.Sep c (moveFreePoint X y) :=
      (all _).mpr ⟨y, h1, h2, congruent_refl _⟩
    refine (least_congruent k).trans (Eq.trans ?_ least.symm)
    exact least_eq s (a := 0) (b := 6) (by decide) first
  refine ⟨X, ⟨sep.1, fun y hy d => ?_, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_,
    fun i j h => ?_⟩
  · refine (region y).mpr ⟨hy, fun i hi => (inner_moved (sep.1 i) d).trans ?_⟩
    have := room_of_table sep.1 coord (by push_cast; exact lo) (room i hi)
    norm_num at this ⊢
    linarith
  · exact greatest h0 h1 least good same (a := 0) (b := 6) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes29

end

#print axioms Tammes29.tammes_29_points
