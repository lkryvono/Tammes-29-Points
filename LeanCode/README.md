# LeanCode

The Lean proof consists of two libraries. `Tammes` holds the parts that do not depend on the number
of points: 521 modules with 100,202 lines. `N29` is the proof for 29 points: 30 modules with 1,845
lines, which are described below, and 34,512 data modules of the certificates. The data modules are
stored in [Certificates](../Certificates), and [unpack.py](../unpack.py) writes them into the folder
`N29`. This folder is the source directory of the two libraries: the module `N29.Main` is the file
[N29/Main.lean](N29/Main.lean). The proof ends in
[Showcase29_WithProofs.lean](../Showcase29_WithProofs.lean), which derives the theorem
`Tammes29.tammes_29_points` from `N29.tammes29`.

## The proof for 29 points

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem in terms of inner products (`N29.Tammes29`), with the coordinates of the points to twelve decimal places. The point with the number 9 can be moved; the other 28 points are the *core*. (Section 1) |
| `Base` | The cutoff `N29.c0`, the triangulation `N29.faces` of the convex hull of the best configuration and its edges. |
| `RefData`, `RefA`, `RefB`, `RefC`, `Ref` | The best configuration exists: an exact solution of the equations of the 54 contacts near the decimal table (`N29.exists_X`). (Section 15) |
| `None` | There are no 30 points at this distance (`N29.none30`). The proof is direct and short, because the best 30 points have a smaller least distance: all degrees of the hull are from 4 to 8, a vertex of degree 8 is excluded by the costs of its star, the prices of the stars exclude 121 of the other 127 classes of degrees, a search leaves 43 triangulations for the last 6 classes, and each of them has a small tree. (Section 5) |
| `Star30` | The prices of the stars for 30 points, with the same bounds for a star as for 29 points: they exclude 121 of 127 classes of degrees (`N29.Star30.none`). (Section 10) |
| `More`, `Marks`, `Cases` | The degrees of the vertices of the hull: no degree is larger than 9 (`N29.lt_high`), and there are five cases (`N29.cases`): all degrees from 4 to 7; one vertex of degree 8; one of degree 9; two of degree 8; one of degree 3, whose neighbours have the degrees 668, 677, 678, 688, 777 or 778. (Section 5) |
| `StarPrices` | The three prices of the stars for each of the 54 classes of degrees that are searched (`N29.StarJ.C00.s1`, `N29.StarJ.C00.s2`, `N29.StarJ.C00.s3` and so on), and the result that the other 65 classes do not occur. (Section 6) |
| `SlimK`, `SlimCut` | The arguments that end the search early never apply to a part of a triangulation that belongs to a configuration at this distance (`N29.Cut.cutsP0`). (Section 7) |
| `ColFin`, `ColFinT` | The test for the complete triangulations of the search (`N29.Fin.never`). (Section 6) |
| `FinT` | The comparison of a triangulation that the search leaves with one of the list: a numbering that maps one to the other carries the result over (`N29.good_iso`, `N29.goodB`). (Section 6) |
| `EndT`, `SymT` | The ends of a tree of boxes in a box that contains no configuration (`Tammes.CertK.out_of_dead`), and the ends in the image of such a box, or of a box that is treated separately, under the rotation of order two that maps the triangulation 7 to itself (`N29.leaf_dead_aut`, `N29.leaf_into_aut`, `N29.rot7`). (Sections 11 and 12) |
| `Maps`, `Left`, `Left8` | Two lists of triangulations that contain everything the first two searches leave: 133,925 with degrees 4 to 7 (`N29.left` without the first one, which is the hull of the best configuration), and 2,293 with a vertex of degree 8 (`N29.left8`). (Sections 6 and 9) |
| `Exc` | The words around an exceptional vertex, and the searches for the last three cases: one vertex of degree 9 (`N29.search9`), two of degree 8 (`N29.search88`), and one of degree 3 (`N29.Oct.search3`, in the folder `Oct`). (Section 10) |
| `LocK`, `Loc` | Local uniqueness: in a neighbourhood of the best configuration the core is the only one (`N29.local_unique`). (Section 14) |
| `Flip` | The end of the proof if some triangulations lead to the best configuration instead of a contradiction (`N29.tammes29_good`). These are, besides that of the best configuration, the triangulations 7, 22 and 26018; the comment at the beginning of the file names only the last two, because the proof for 7 came later. (Section 12) |
| `Main`, `Final` | The theorem for given lists of triangulations: if every triangulation of the lists agrees with the best configuration or is excluded, the theorem follows (`N29.tammes29_rest`). |
| `Proof` | The theorem `N29.tammes29`: here the lists, the certificates and the exceptional cases are put together. This is the module that needs all others. |

The points have the numbers 0 to 28, as in the statement. *At this distance* means: with pairwise
inner products at most `N29.c0`, a rational number slightly above the largest inner product of the
best configuration; every configuration at least as good as the best one has this property. A
*class* is the list of the numbers of vertices of degree 4, 5, 6 and 7. The sections are those of
[analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).

## The library Tammes

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `Angles`, `LeastDistance`, `Lib` | 4 | Configurations with inner products at most $c$ (`Tammes.Sep`) and congruent configurations; the translation between inner products and angular distances. `Lib` lists the modules of Mathlib that the library imports. |
| Convex hull | `Geo…` | 11 | The convex hull of a configuration that admits no further point: its faces, cut into triangles, form a triangulation of the sphere (`Tammes.IsHull`, `Tammes.exists_hull`). The half angles of a spherical triangle and the sums of the angles at a vertex. |
| One triangle | `Face…` (without `FaceCol…`, `FaceStar…`, `FaceBox…`) | 12 | The angle functions of one side of a spherical triangle, bounds of their second derivatives, and tables of bounds on a grid. A table that passes the checks bounds the functions for all triangles that occur (`Tammes.FaceK.Tab.cov`). |
| Basic inequality | `MainHull`, `MainGrid`, `MainRow`, `MainCol`, `FaceCol…` | 6 | The sum over all triangles of a hull with weights at the vertices and multipliers at the edges (`Tammes.Metric.basic`), and bounds for one triangle from the tables (`Tammes.Grid.Cov.grid`, `Tammes.sum_colours`). |
| Degrees | `Deg…`, `GeoClique…` | 20 | Conditions on weights which show that a larger number of points is impossible (here 30 points, `N29.none30`), that the degrees of the vertices are bounded (`Tammes.mark_hub`, `Tammes.no_pair`), and that every cycle of three edges is a triangle of the hull (`Tammes.IsHull.cliqueP`). |
| Prices of the stars | `Star…`, `FaceBox…` | 40 | The star of a vertex consists of the triangles at this vertex. Lower bounds for the cost of one star, of the stars of two neighbours and of a star with the stars of all neighbours, in terms of the degrees; from them a price for every vertex, and the theorems that the prices exclude a class of degrees or bound its search (`Tammes.Star.slack`, `Tammes.Star.none`). `FaceBox…` improves such a bound by a division of the possible side lengths into boxes (`Tammes.Star.ring_box`). `StarHub`, `StarOut`, `StarRound`, `StarTwo` and `StarThree` treat the words around a vertex of degree 8 or 9, around two vertices of degree 8 and around a neighbour of a vertex of degree 3. |
| Prices from weighted stars | `Wgt…`, `Join…`, `Box…` | 23 | In a star with the stars of all neighbours the triangles may count with different weights. Lower bounds for such weighted costs, again with boxes of side lengths (`Tammes.Star.ring_wgt`), and the prices for a class that follow from ordinary and weighted costs together (`Tammes.Join.slack`). |
| Prices of a vertex of degree 8 or 9 | `HubPrice`, `HubOut`, `HubOutW` | 3 | The star of a vertex with eight or nine neighbours together with the stars of these neighbours: one price for each word of degrees (`Tammes.Star.HubO.one`), and the words that are too dear do not occur (`Tammes.Star.word_out`). |
| Words around a vertex of degree 3 | `ThreeWords` | 1 | The degrees around a neighbour of the vertex of degree 3, for all numbers of vertices that Euler's formula leaves (`Tammes.ThreeW.three_words`). |
| Packets of a large subdivision | `PackCl` | 1 | The subdivision for one triangulation is cut into packets, which are separate modules. This program joins them: an open box of one packet is the first box of another one. |
| Early ends of the search | `Cut…`, `Joint…`, `Slim…`, `Short…` | 41 | The arguments for a part of a triangulation: the packing of stars, pairs and stars with a second ring (`Tammes.Cut.pack`), the inequality for the angles with one bound for all unknown triangles (`Tammes.Cut.angle`), and both together (`Tammes.Cut.joint`). `Slim…` and `Short…` are faster forms of the tests and the proofs that they are correct. |
| Search with four accounts | `Big…` | 33 | The checker that replays the stored search, with three systems of prices and with early ends, and its soundness theorem (`Tammes.Big.W.found_all`). |
| The first star | `Rep…` | 13 | The search may start with any vertex of a chosen degree and with any of its neighbours. Among all these stars one is the first in a fixed order, and a state is closed when another star comes earlier (`Tammes.Big.Rep.rep_ok`). |
| Search side by side | `Lane…` | 56 | A second checker for the search. It treats many paths of the search at the same time: the states of all paths are packed into a few long natural numbers, and one operation of the kernel changes all of them. The proof that it gives the same result (`Tammes.Lane.closed`). |
| Search from an exceptional vertex | `Bigg…`, `Oct…` | 34 | The checker for a search with degrees up to 8 that starts at a vertex of degree 8 or 9 or at a neighbour of a vertex of degree 3, and its soundness theorems (`Tammes.Bigg.Oct.found`, `Tammes.Bigg.Oct.found3`). |
| Complete triangulations | `Col…` | 9 | A complete triangulation of the search is excluded with the prices of its triangles for a second colouring of the vertices, or it is in the stored list. The test treats all triangles at once (`Tammes.ColB.never_JC2`). |
| Faster forms of the checkers | `Fast…`, `Unroll`, `WriteOut` | 14 | The checkers of the search written in a way that costs the kernel less time, and the proofs that they give the same results. |
| Search over triangulations | `Gen…`, `Wide…`, `FaceStarK` | 76 | Definitions and theorems for the search over all triangulations with given numbers of vertices of each degree: states with holes, the tables of prices, the lists of triangulations. |
| Certificates for one triangulation | `Cert…`, `Code…`, `MainRun`, `MainTree`, `MainEnds`, `MainBlk…` | 38 | A certificate consists of integer weights and shows that a triangulation, or a box of edge lengths of a triangulation, does not occur (`Tammes.SOut.of_cert`, `Tammes.CertK.oneB_sound`, `Tammes.CertK.Row.one_sound`). Chains and trees of boxes lead to a contradiction or to a neighbourhood of the best configuration (`Tammes.CertK.run_sound`, `Tammes.CertK.split_sound`, `Tammes.CertK.near_of_into`). |
| Trees of boxes | `Row…`, `Split…`, `Tree…` | 11 | Faster forms of the checkers for the trees of boxes: a part of a tree is one natural number (`Tammes.CertK.Flat.part_into`), and a triangulation whose boxes are all excluded does not occur. |
| Polynomials of degree three | `Tay…`, `Cub…` | 47 | Sharper certificates for the boxes near the best configuration. The angles of a triangle are replaced by polynomials of degree three in the inner products of its corners, and the errors are bounded (`Tammes.Cub.face_line`). A combination of the sums of the angles then makes the box smaller (`Tammes.Cub.pass_ok`) or shows that it contains no configuration. |
| Local uniqueness | `Loc…` | 19 | Weighted angle sums at the vertices along a path between two configurations: in a neighbourhood of the best configuration there is no other one (`Tammes.Loc.K.Inst.unique`), and in a larger box the edge lengths are improved step by step (`Tammes.Loc.K.Frame.goes_run`). |
| Existence | `Ref…` | 4 | The best configuration as an exact zero of a system of equations near its decimal approximation (`Tammes.RefK.Data.exists_ref`). |
| Assembly | `Main`, `MainCase`, `MainCases`, `MainDeg`, `MainExc` | 5 | Optimality and uniqueness from the parts of the proof (`Tammes.Open.congruent`, `Tammes.OpenCase.end`). |

## Checkers and soundness theorems

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel
proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The files that define checkers import only the core of Lean, and most of
them have names that end with `K` or `Kernel`. The commands `packed`, `packedB`, `star_table4`,
`blk_steps` and similar ones write number literals and definitions, which the kernel checks like
every other term. No file uses `native_decide` or an additional axiom, and `sorry` occurs only in
[Showcase29.lean](../Showcase29.lean), which states the theorem without its proof.

## Names in the comments

Triangles of the hull are called tiles, triangulations are also called maps, and the best
configuration is called the reference. Some comments name programs and files in `work/…` and
`cert/…`, or a worker with a letter. They tell how a module was written. These programs and files
are not part of the repository, and nothing in the verification depends on them: the kernel checks
everything that the modules state.
