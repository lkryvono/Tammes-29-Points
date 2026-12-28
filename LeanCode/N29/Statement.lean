import Tammes.Model

/-! # The theorem for 29 points

The rational point table is `upstream/29/data/best.txt`, rounded to 12 decimals (Table 1 of the paper).

One point, number 9, is not fixed: it can be moved a little without coming too close to another point. The other 28 points form the
rigid core. -/

namespace N29
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 29 → Fin 3 → ℤ := ![
  ![-590539174330, -429091672648, -683479202351], ![843212174410, -1860894623, -537577683687], ![531895076993, -752647810450, -388083625647],
  ![707963057639, -296967404027, 640779735918], ![-387483624964, -224034705408, 894239839840], ![-917853701092, 342815951300, 200054509884],
  ![-112038430983, -853413465358, -509050927834], ![949486591762, 311647990431, 36752443776], ![-963020845740, -191976868566, -189038971129],
  ![932458369847, -360859425916, 17374211657], ![603191018083, 709074833847, -365203334744], ![226251469303, 13470202969, 973975783205],
  ![-208400870842, 628525964316, -749349177095], ![136289684368, -613362532959, 777953420904], ![-725940432441, 219066247843, -651935938267],
  ![-635882480905, -763483817333, -112897879291], ![-629325421459, 736273142752, -248699363023], ![515116260717, -812862618739, 271863202734],
  ![83980836479, 628916631471, 772923728296], ![375455715772, 336178060714, -863722939946], ![443746000124, 857326019146, 260924480009],
  ![677193729028, 365215633049, 638769281307], ![-538317787083, 402835730932, 740227893283], ![-811030870163, -408448067078, 418806762295],
  ![11142399976, 973667060312, -227702223499], ![-133007972344, -951993218649, 275713240412], ![-337714212628, 882068963517, 328486611888],
  ![370247782701, -326676024414, -869597236931], ![-190981619753, 7872339490, -981562044492]]

/-- `X` with the point `y` in place of the point number 9: the core of `X` and another point -/
def fill (X : Fin 29 → V) (y : V) : Fin 29 → V := fun i => if i = 9 then y else X i

/-- There is a configuration `X` of 29 unit vectors with largest inner product `c`; `c` lies in an interval of length `2·10⁻¹³`, the coordinates of
`X` are known up to `10⁻¹¹`, exactly 54 pairs have the inner product `c`, and none of these pairs contains the point number 9. The configurations
of 29 unit vectors whose inner products are at most `c` are, up to isometries and the numbering, exactly the following: the 28 points of `X` other
than number 9 (the core), together with a unit vector `y` whose inner products with the points of the core are at most `c`. All of them contain the
54 pairs with inner product `c`; in particular no 29 points have a larger least angle. -/
def Tammes29 : Prop := ∃ (c : ℝ) (X : Fin 29 → V),
  (780281415948617 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (780281415948817 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 29 × Fin 29 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 54 ∧
  (∀ i, i ≠ 9 → ⟪X 9, X i⟫ < c) ∧
  ∀ Y : Fin 29 → V, Sep c Y ↔ ∃ y : V, ‖y‖ = 1 ∧ (∀ i, i ≠ 9 → ⟪y, X i⟫ ≤ c) ∧ Congruent Y (fill X y)

end N29
