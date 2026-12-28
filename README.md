# The Tammes problem for 29 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Tammes problem for $N=29$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 28 of the 29 points have the same places in all best configurations, up to orthogonal
transformations and relabelling of the points, and that the last point can be moved in a small
region without changing the least distance. It also says where the points lie: the coordinates of
one best configuration are given up to $10^{-11}$, the least distance is the angle
$38.7136511938\ldots^\circ$, and the 54 pairs of points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 29 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 29 equal caps that do not overlap: their angular
diameter is then $38.7136511938\ldots^\circ$. Of the 28 caps in the fixed places five touch five
others, fourteen touch four, and nine touch three. The last cap lies in a hole between them, which
is larger than the cap. The arcs that join the centres of touching caps divide the sphere into
twelve triangles, ten quadrilaterals, five pentagons and one heptagon, and the free point lies in
the heptagon. Its distance from all other points can be made larger than $38.88^\circ$. The core
has no symmetry. One of the contacts is almost superfluous: if two caps that touch each other are
moved apart until one of them touches another cap, one finds a second configuration that cannot be
improved by small changes. Its least distance is $38.713630\ldots^\circ$, which is smaller than
$d(X)$ by only $0.00002^\circ$. The proof has to separate the two. These last statements are not
part of the theorem.

**Size.** The proof is large. The data of its certificates are 72 GB in the files of the release,
97 GB as Lean files, and 232 GB more after the compilation. A complete build takes about 2,299
hours of CPU time. This is about 48 days with two processes at a time, which is all that a common
limit for open files (131,072) allows, and at least 36 hours on 64 processors with a higher limit.
To read the statement and its definitions, only [Showcase29.lean](Showcase29.lean) and Mathlib are
needed. Read [Building](#building) before a build on a computer that others use, too.

![A best configuration of 29 points on the unit sphere, rotating: 29 equal caps around the points, 54 arcs that join the centres of caps that touch, and the free point in a separate colour.](Visualization/tammes-29-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{28})$ of 29 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 28}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,28$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

The point with the label 9 plays a special role. The points $z_i$ with $i\ne9$ of a configuration
$Z=(z_0,\ldots,z_{28})$ are called the *core* of $Z$, and $z_{9}$ is called its *free point*. Let

```math
R(Z)=\lbrace y\in S^2:\ \angle(y,z_i)\ge d(Z)\ \text{for all}\ i\ne9\rbrace
```

be the set of the places that are allowed for the free point. For $y\in R(Z)$ let $Z^y$ be the
configuration $Z$ with the free point at the place $y$; the points of the core remain where they
are.

Let $X^0=(x^0_0,\ldots,x^0_{28})$ be the following 29 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,28$.

```math
X^0=\left(\begin{array}{rrr}
-0.590539174330 & -0.429091672648 & -0.683479202351\\
0.843212174410 & -0.001860894623 & -0.537577683687\\
0.531895076993 & -0.752647810450 & -0.388083625647\\
0.707963057639 & -0.296967404027 & 0.640779735918\\
-0.387483624964 & -0.224034705408 & 0.894239839840\\
-0.917853701092 & 0.342815951300 & 0.200054509884\\
-0.112038430983 & -0.853413465358 & -0.509050927834\\
0.949486591762 & 0.311647990431 & 0.036752443776\\
-0.963020845740 & -0.191976868566 & -0.189038971129\\
0.932458369847 & -0.360859425916 & 0.017374211657\\
0.603191018083 & 0.709074833847 & -0.365203334744\\
0.226251469303 & 0.013470202969 & 0.973975783205\\
-0.208400870842 & 0.628525964316 & -0.749349177095\\
0.136289684368 & -0.613362532959 & 0.777953420904\\
-0.725940432441 & 0.219066247843 & -0.651935938267\\
-0.635882480905 & -0.763483817333 & -0.112897879291\\
-0.629325421459 & 0.736273142752 & -0.248699363023\\
0.515116260717 & -0.812862618739 & 0.271863202734\\
0.083980836479 & 0.628916631471 & 0.772923728296\\
0.375455715772 & 0.336178060714 & -0.863722939946\\
0.443746000124 & 0.857326019146 & 0.260924480009\\
0.677193729028 & 0.365215633049 & 0.638769281307\\
-0.538317787083 & 0.402835730932 & 0.740227893283\\
-0.811030870163 & -0.408448067078 & 0.418806762295\\
0.011142399976 & 0.973667060312 & -0.227702223499\\
-0.133007972344 & -0.951993218649 & 0.275713240412\\
-0.337714212628 & 0.882068963517 & 0.328486611888\\
0.370247782701 & -0.326676024414 & -0.869597236931\\
-0.190981619753 & 0.007872339490 & -0.981562044492
\end{array}\right)
```

Let $K$ be the set of the following 54 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,6),\ (0,8),\ (0,14),\ (0,15),\ (0,28),\ (1,7),\ (1,19),\ (1,27),\ (2,6),\\
(2,17),\ (2,27),\ (3,11),\ (3,17),\ (3,21),\ (4,11),\ (4,13),\ (4,22),\ (4,23),\\
(5,8),\ (5,16),\ (5,22),\ (6,15),\ (7,10),\ (7,21),\ (8,14),\ (8,15),\ (8,23),\\
(10,19),\ (10,20),\ (10,24),\ (11,13),\ (11,18),\ (11,21),\ (12,16),\ (12,19),\ (12,24),\\
(12,28),\ (13,17),\ (13,25),\ (14,16),\ (14,28),\ (15,23),\ (15,25),\ (16,26),\ (17,25),\\
(18,21),\ (18,22),\ (18,26),\ (19,27),\ (20,21),\ (20,24),\ (22,26),\ (24,26),\ (27,28).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{28})$ of 29 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 29 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to one of the configurations $X^{y}$ with $y\in R(X)$.
2. Every point $y\in S^2$ with $\lVert y-x_{9}\rVert\le1/1000$ belongs to $R(X)$.
3. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,28$ and $k=0,1,2$.
4. The least distance satisfies $38.7136511938^\circ\lt d(X)\lt38.7136511939^\circ$ and
   $|\cos d(X)-0.780281415948717|\le10^{-13}$.
5. For $0\le i\lt j\le28$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X^{y}$
with $y\in R(X)$. So the core is the same in all best configurations, up to orthogonal
transformations and relabelling, and the free point may be placed wherever its distances are large
enough. The second property says that the free point can really be moved. The label 9 does not
occur in $K$: the 54 pairs consist of points of the core, and they touch each other in every
configuration $X^{y}$.

`tammes_29_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase29.lean](Showcase29.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 54 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees. In the definitions below `freeRegion X` is the set $R(X)$, and `moveFreePoint X y` is the
configuration $X^y$.

```lean
theorem tammes_29_points :
    ∃ X : Fin 29 → Point,
      IsMaximizerWithFreePoint X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      38.7136511938 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 38.7136511939 ∧
      |Real.cos (leastDistance X) - 0.780281415948717| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 29 → Point` has the members `Y 0`, …, `Y 28`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 29)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 29 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 29 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 29 → Point) (i j : Fin 29) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 29 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 29)),
    ∀ i, Y i = U (Z (σ i))

def core : Set (Fin 29) :=
  {i | i ≠ 9}

def freeRegion (Z : Fin 29 → Point) : Set Point :=
  {y | ‖y‖ = 1 ∧ ∀ i ∈ core, leastDistance Z ≤ angularDistance y (Z i)}

def moveFreePoint (Z : Fin 29 → Point) (y : Point) : Fin 29 → Point :=
  fun i => if i = 9 then y else Z i

def IsMaximizerWithFreePoint (Z : Fin 29 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y, ‖y‖ = 1 → ‖y - Z 9‖ ≤ 1 / 1000 → y ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔ ∃ y ∈ freeRegion Z, Congruent Y (moveFreePoint Z y))
```

<table><tr><td>

**Dependencies:** The proof of `tammes_29_points` in
[Showcase29_WithProofs.lean](Showcase29_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.780282$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 29 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to one of the configurations $X^y$ with $y\in R(X)$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the 28 points of the core.
  An interval form of Newton's method shows that they have a solution near the table $X^0$. For
  the free point the proof takes a point of the sphere with explicit rational coordinates, whose
  distances from the other points are larger than those of the pairs of $K$. This gives the
  configuration $X$ with the properties 2 to 5.
* **No further point.** There are no 30 points on the sphere with distances of at least $d_0$.
  This follows from the bounds for the costs that are described below, applied to triangulations
  with 30 vertices, and from a short search. So every point of the sphere has a distance of less
  than $d_0$ from a point of $Y$, and the circle through the corners of a face of the convex hull
  of $Y$ has an angular radius of less than $d_0$. The convex hull, with its faces cut into
  triangles where necessary, is a triangulation of the sphere with 29 vertices, 81 edges and 54
  triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that no vertex has more than nine neighbours. More precise
  weights, which also distinguish a few chosen vertices and their neighbours, exclude most of the
  triangulations in which a vertex has three, eight or nine neighbours. Five kinds of
  triangulations are left: every vertex has between four and seven neighbours; one vertex has
  eight neighbours; one vertex has nine; two vertices have eight; or one vertex has three, and its
  neighbours have six, seven or eight. All the other vertices have between four and seven
  neighbours.
* **Closed paths of three edges.** Three vertices that are joined to each other by edges are
  always the corners of one of the triangles, except the three neighbours of a vertex with three
  neighbours. If this is wrong, one considers three such vertices for which the angles between the
  three edges have the smallest possible sum. Then at each of them at least three triangles lie
  between the two edges, and the angle between these edges is larger than a right angle. All edges
  are shorter than $90^\circ$. So by the law of cosines each of the three edges is longer than the
  other two, which is impossible.
* **The costs of the triangles.** The proof assigns a cost to every triangle. The costs are not
  negative, and their sum over all triangles is the same number for all configurations. The
  inequality, applied to a part of the triangulation, gives lower bounds for the cost of all
  triangles at one vertex, at two neighbouring vertices, and at a vertex and all its neighbours.
  These bounds depend only on the numbers of neighbours of the vertices. For most of the bounds of
  the last kind the possible lengths of the edges are divided into boxes, and every box has its
  own weights. A second cost is made for triangulations with many vertices that have four or seven
  neighbours. The numbers of the vertices with four, five, six and seven neighbours satisfy two
  linear equations, which have 119 solutions. Combinations of the bounds show that 65 of the
  solutions do not occur.
* **The search.** For each of the other 54 solutions a search builds the triangulations triangle
  by triangle. Every vertex has three prices, which depend on the numbers of neighbours of the
  vertex and of its neighbours. The first one comes from the bounds for the costs, where the
  triangles at the vertex itself may count more than the others, and the other two from prices for
  the single triangles. For each of the three prices the sum over all vertices has a budget, and a
  partial triangulation whose prices exceed one of the budgets is not continued. The search starts
  at a vertex that is the first one in a certain order. If another vertex turns out to come
  earlier in this order, the partial triangulation is not continued either. So most triangulations
  are found only once.
* **Three arguments for a part of a triangulation.** The search also stops when one of three other
  arguments shows that the known part cannot be completed. The first one uses many bounds for the
  costs at the same time: groups of triangles that may overlap get multiples such that no triangle
  is counted too often. The second one is the inequality for a triangulation, applied when only a
  part of the triangles is known. Every known triangle has its own bound, and all unknown
  triangles share one bound, which is corrected by a term for each corner. The third one is the
  sum of the two others and is the strongest. None of them needs to know the rest of the
  triangulation. They end the search in 38,630,908 places.
* **The result of the search.** The finished triangulations are tested once more, with prices for
  the single triangles that depend on the numbers of neighbours of six vertices, the corners of
  the triangle and the vertices opposite to its sides. The inequality remains true if these
  numbers are replaced by any other numbers between four and seven, and most of the finished
  triangulations are excluded by such a replacement or by one inequality of the kind described
  below. Lean does not trust the program that found the steps of the search: the kernel repeats
  the whole search, with 171,534,112 branches. Every triangulation that it leaves is in a list of
  133,925 triangulations, one of which is that of $X$.
* **A vertex with eight neighbours.** For the second kind of triangulations the costs of the
  triangles at this vertex, at its neighbours and at the vertices far away from it leave 15,939
  possibilities for the numbers of neighbours. The search for these possibilities leaves 2,293
  triangulations. They are excluded like the other triangulations below.
* **The other exceptional vertices.** In the last three kinds of triangulations the proof looks at
  the vertex with nine neighbours, at one of the two vertices with eight, or at a neighbour of the
  vertex with three. Here the inequality is used with weights that are made for the numbers of
  neighbours around this vertex. It leaves only 261, 6,228 and 40,384 possibilities. A search for
  these possibilities leaves only seven triangulations, which are excluded like the other
  triangulations below.
* **The other triangulations.** For 32,350 triangulations of the first list one inequality with
  weights made for the triangulation shows that no configuration has it. For the 101,571 others
  besides that of $X$ and three similar ones several inequalities and case distinctions shorten
  the possible intervals for the lengths of the edges step by step until nothing is left. With the
  three similar triangulations, which are treated below, these are 59,993,289 inequalities. The
  sixteen triangulations with the largest numbers of inequalities need 37 per cent of them. A
  numerical search found configurations with these triangulations whose least distance is smaller
  than $d(X)$ by at most $0.08^\circ$; this explains why they are difficult, but it is no part of
  the proof.
* **The triangulation of $X$.** If $Y$ has this triangulation, then 432,705 inequalities and
  164,742 case distinctions on the length of an edge show that the inner products of $Y$ at the
  edges lie in one box, that is, in one list of intervals. This box contains the two
  configurations described above. It is long in the directions in which the least distance changes
  very little. There the angles of the triangles are replaced by polynomials of degree three in
  the inner products, with a bound for the error. The angles at each vertex have the sum $2\pi$.
  This gives equations between the inner products, which make the intervals shorter. After 319
  repetitions, with 34 case distinctions between them, the second configuration is excluded, and
  the inner products of $Y$ at the 76 edges between points of the core, after a relabelling of the
  points, differ from those of $X$ by at most $1303/1000000$.
* **Three similar triangulations.** Three triangulations of the first list differ from that of $X$
  only in one or two quadrilaterals, which are divided by the other diagonal. The four corners of
  each of these quadrilaterals almost lie in a plane, and a very small motion of the points
  exchanges the diagonals. The inequalities cannot exclude these triangulations. For them the
  proof shows the same as for the triangulation of $X$: the inner products of $Y$ at the 76 edges
  are close to those of $X$. The equations give the bounds for the common edges, and the angles
  around a vertex give those for the missing diagonals.
* **A triangulation that needs the equations, too.** For one other triangulation the best
  configuration that a numerical search found has a least distance only a little below that of
  $X$. The inequalities exclude everything except a small box around this configuration. There the
  equations with polynomials of degree three are used again: after 4,863 repetitions, with 548
  case distinctions, no part of the box is left. One of the three similar triangulations has such
  boxes, too, besides the one around $X$.
* **Uniqueness of the core.** The free point lies in a hole of the core with five corners, which
  is cut into triangles by two diagonals; the angle sums at the corners of the hole determine the
  lengths of these diagonals. The angles at the vertices of the core add up to $2\pi$ in $X$ and
  in $Y$. Twenty-five combinations of these equations are linear relations between the differences
  of the inner products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the
  relations force all differences to be zero. So $X$ and $Y$ have the same core, up to an
  orthogonal transformation and the relabelling, and the free point of $Y$ lies in $R(X)$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase29.lean](Showcase29.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase29_WithProofs.lean](Showcase29_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N29/Statement.lean](LeanCode/N29/Statement.lean): the theorem in the form of the
  library, `N29.Tammes29`, with inner products in place of distances.
  [LeanCode/Tammes/LeastDistance.lean](LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N29/Proof.lean](LeanCode/N29/Proof.lean): the end of the proof, `N29.tammes29`.
- [LeanCode/N29/Ref.lean](LeanCode/N29/Ref.lean): the existence of the configuration $X$,
  `N29.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [LeanCode/Tammes/Ref.lean](LeanCode/Tammes/Ref.lean).
- [LeanCode/Tammes/GeoMain.lean](LeanCode/Tammes/GeoMain.lean): the convex hull as a
  triangulation, `Tammes.exists_hull`.
- [LeanCode/Tammes/MainHull.lean](LeanCode/Tammes/MainHull.lean): the inequality for a
  triangulation, `Tammes.Shows.basic`.
  [LeanCode/Tammes/FaceCov.lean](LeanCode/Tammes/FaceCov.lean): the tables bound the functions of
  a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N29/None.lean](LeanCode/N29/None.lean): no 30 points have distances of at least $d_0$
  (`N29.none30`). [LeanCode/N29/More.lean](LeanCode/N29/More.lean): every vertex has at most nine
  neighbours (`N29.lt_high`). [LeanCode/N29/Cases.lean](LeanCode/N29/Cases.lean): the five kinds
  of triangulations (`N29.cases`).
- [LeanCode/Tammes/GeoCliqueP.lean](LeanCode/Tammes/GeoCliqueP.lean): three vertices that are
  joined to each other are the corners of a triangle, `Tammes.IsHull.cliqueP`.
- [LeanCode/Tammes/StarPatch.lean](LeanCode/Tammes/StarPatch.lean): the lower bounds for the costs
  of the triangles at one vertex, at two neighbouring vertices, and at a vertex and its
  neighbours, `Tammes.Star.Hyp.L_ge`, `Tammes.Star.Hyp.D_ge` and `Tammes.Star.Hyp.R_ge`.
  [LeanCode/Tammes/StarSum.lean](LeanCode/Tammes/StarSum.lean): the combination of the bounds for
  all vertices (`Tammes.Star.sum_Ev`).
  [LeanCode/N29/StarPrices.lean](LeanCode/N29/StarPrices.lean): the three prices of the vertices
  for the 54 solutions that are searched (`N29.StarJ.C00.s1`, `N29.StarJ.C00.s2`,
  `N29.StarJ.C00.s3` and so on), and the 65 solutions that do not occur (`N29.none`).
- [LeanCode/Tammes/CutPack.lean](LeanCode/Tammes/CutPack.lean),
  [LeanCode/Tammes/CutAngle.lean](LeanCode/Tammes/CutAngle.lean) and
  [LeanCode/Tammes/CutJoint.lean](LeanCode/Tammes/CutJoint.lean): the three arguments for a part
  of a triangulation, `Tammes.Cut.pack`, `Tammes.Cut.angle` and `Tammes.Cut.joint`.
  [LeanCode/N29/SlimCut.lean](LeanCode/N29/SlimCut.lean): they never apply to a part of a
  triangulation that belongs to a configuration (`N29.Cut.cutsP0`).
- [LeanCode/Tammes/RepSound.lean](LeanCode/Tammes/RepSound.lean): the order of the first vertex
  (`Tammes.Big.Rep.rep_ok`). `N29.search` and `N29.search8`: the results of the search for the
  first two kinds. [LeanCode/N29/Exc.lean](LeanCode/N29/Exc.lean): the results for one vertex with
  nine neighbours and for two with eight (`N29.search9`, `N29.search88`). `N29.Oct.search3`: the
  result for a vertex with three neighbours. The data of the searches are in the folders `L` and
  `Oct` of `LeanCode/N29`, which `unpack.py` writes.
- [LeanCode/Tammes/StarHub.lean](LeanCode/Tammes/StarHub.lean): the possible numbers of neighbours
  around a vertex with eight neighbours, `Tammes.Star.hub_words`.
  [LeanCode/Tammes/StarHubs.lean](LeanCode/Tammes/StarHubs.lean) and
  [LeanCode/Tammes/StarThreeGate.lean](LeanCode/Tammes/StarThreeGate.lean): the same for a vertex
  with nine neighbours and for a neighbour of a vertex with three (`Tammes.Star.hub_round`,
  `Tammes.Star.hub_three`).
- [LeanCode/Tammes/Cert.lean](LeanCode/Tammes/Cert.lean): a triangulation is excluded by one
  inequality (`Tammes.SOut.of_cert`).
  [LeanCode/Tammes/MainRun.lean](LeanCode/Tammes/MainRun.lean): the steps that shorten the
  intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [LeanCode/Tammes/CertSplit.lean](LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [LeanCode/Tammes/TayLine.lean](LeanCode/Tammes/TayLine.lean): the
  bounds for the angles by polynomials of degree three (`Tammes.Cub.face_line`).
- `LeanCode/N29/COutL.lean` (written by `unpack.py`): the other triangulations of the first list
  are excluded, up to three, which lead to $X$ (`N29.goodL`);
  [LeanCode/N29/Flip.lean](LeanCode/N29/Flip.lean): the end of the proof from all these results
  (`N29.tammes29_good`). `LeanCode/N29/R0.lean` (written by `unpack.py`): the triangulation of $X$
  leads to the neighbourhood of $X$ (`N29.R0.near`).
- [LeanCode/N29/Loc.lean](LeanCode/N29/Loc.lean): uniqueness in this neighbourhood,
  `N29.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique_part` in
  [LeanCode/Tammes/LocHoles.lean](LeanCode/Tammes/LocHoles.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase29.lean](Showcase29.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase29_WithProofs.lean](Showcase29_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code: the library `Tammes` with the definitions, the checkers and the theorems that do not depend on the number of points (521 modules), and the library `N29` with the 30 readable modules of the proof for 29 points. |
| [Certificates](Certificates) | The data of the certificates: 34,512 further Lean modules in 221 compressed files, 71.9 GB together, for the tables of the functions of a side, the numbers of neighbours, the costs of the triangles, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. The largest part of them, 71.7 GB, is in the release `certificates` of this repository; see [Certificates](Certificates). |
| [unpack.py](unpack.py) | Writes the data of the certificates into `LeanCode/N29` and compares all modules with their SHA-256 values. |
| [Visualization](Visualization) | The animation above, an SVG file of 433 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To load the files of the release, to unpack the data of
the certificates and to compile both showcase files with everything that they import, run

```sh
gh release download certificates --dir Certificates
python3 unpack.py
lake exe cache get
cat /proc/sys/fs/file-nr      # Linux: read the note on open files first
LEAN_NUM_THREADS=2 lake build $(cd LeanCode/N29; sed -n 's/^import //p' COutL.lean Exc.lean Flip.lean R0.lean L/All.lean L/Search8.lean Oct/Out.lean Oct/Search3.lean)
LEAN_NUM_THREADS=1 lake build
```

`Showcase29.lean` produces one expected `sorry` warning. `Showcase29_WithProofs.lean` imports only
the parts of Mathlib that the library uses, because all of Mathlib and the modules of the proof
together are more files than Linux lets one process map by default (65,530 memory maps, the value
of `vm.max_map_count`). The last modules of the proof come close to this limit: `N29.Proof` needs
about 64,000 maps, for 140 GB of files. If Lean reports that it cannot map a file,
`sudo sysctl vm.max_map_count=262144` raises the limit until the next restart of the computer.
`unpack.py` compares all modules with the SHA-256 values of
[Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3 and takes ten
minutes on sixteen processors. `LEAN_NUM_THREADS` is the number of modules that are compiled at a
time. The first `lake build` compiles everything except the last nine modules and the showcase
files. The last modules import the largest parts of the proof, and the second `lake build`
compiles them one after the other, which takes about half an hour.

**Open files on a computer that others use, too.** Every compiled file that Lean maps into memory
counts as an open file until the process ends, and Linux has one limit for the whole computer,
shared by all its users. A module that uses Mathlib holds up to 32,000 open files while it is
compiled, `N29.L.All` and `N29.COutL` hold up to 45,000, `N29.Proof` and
`Showcase29_WithProofs.lean` about 64,000 each, and `lake` itself up to 6,000. These numbers are
calculated from the imports; the largest number of memory maps in one process that was measured in
the last steps of the build is 63,757. The load of a fresh build with the first command above,
measured during the first 10 minutes on a computer on which nothing else ran, was at most 57,024
open files (2,496 of them before the start) with two Lean processes, and at most 24,506 memory
maps in one process. Modules that are compiled later import more. The command
`cat /proc/sys/fs/file-nr` prints the number of open files and, as the last number, the limit. At
the limit the programs of every user of the computer fail, not only Lean. So choose
`LEAN_NUM_THREADS` in the first `lake build` not larger than (limit − open files − 6,000 − 55,000)
/ 32,000; the 55,000 remain free for others. With a limit of 131,072, which some clusters have,
this gives two processes at a time if at most 6,000 files are open before the start, and no more.
Start the second `lake build` on such a computer only while nobody else works on it, and always
with one process. A single `lake build` with two processes is not safe there, because it may
compile two of the last modules at the same time. Many Linux systems have a limit so large that it
does not matter; there `LEAN_NUM_THREADS` can be the number of processors, if the memory suffices
(8 GB for each process are enough for all but 27 modules of the first command; the largest of
them, `N29.Gate9a`, needs 39 GB).

The 35,065 modules of this repository took 2,299 hours of CPU time on Linux, on top of Mathlib.
This is the sum, over all modules, of the time of the last compilation of each module, on several
computers of different speed; they were compiled within 28 hours, while the last certificates were
still being made. No process used more than 140 GB of memory; the largest part of this belongs to
the compiled files of the other modules, which the last modules of the proof map into memory. The
kernel of Lean checks every proof during the compilation, and its time is included. The last
`lake build` completed successfully (43,790 jobs), and the test of the axioms in
`Showcase29_WithProofs.lean` gave only the three standard axioms of Lean (`propext`,
`Classical.choice` and `Quot.sound`). The SHA-256 values of the unpacked modules were equal to
those of the modules that were compiled. The unpacked and compiled repository needs 329 GB of disk
space, without Mathlib and without the files of the release.

This build used many calls of `lake build` for parts of the repository, on up to 14 computers of a
cluster that ran other jobs. Two settings made it faster; they are not part of this repository,
and nobody needs them to check the proof. First, a small library, loaded before Lean with
`LD_PRELOAD`, let Lean read the compiled files of Lean and Mathlib from one large file on the disk
of each computer, instead of opening about 29,000 files on the shared disk for every process. This
file held exact copies: they were compared with the originals on every computer before and after
the build. No module of `Tammes` or `N29` was read in this way. Secondly, the variable
`MIMALLOC_PURGE_DELAY=-1` told Lean to keep memory that it had used, which saved about 5 per cent
of the time. 63 modules were compiled a second time without the library, on 13 computers, and the
compiled files were the same, byte for byte. `N29.Proof`, both showcase files and the test of the
axioms were compiled without the two settings. The CPU time above counts every module once; 9
further hours were spent on modules that were compiled twice or whose compilation was stopped. A
second pass of the compiled modules through the kernel with the program `leanchecker` was not made
for this case.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `29` of
the repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. The largest difference is the way to the triangulations. The reference proof
excludes most of its 188,012 patterns of the numbers of neighbours, and a program goes through
about $3.0\cdot10^{11}$ triangulations that belong to the others. Here the prices and the three
arguments for a part of a triangulation exclude most triangulations before they are complete. The
separate search for the largest term of every triangle is replaced by tables that are common to
all triangles, and the steps in the neighbourhood of the best configuration, with a Taylor
expansion at the end, by comparisons of the angle sums. All weights are new.
