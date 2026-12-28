# Certificates

The computational part of the proof: exact data on which the Lean kernel evaluates the checkers of
[LeanCode](../LeanCode). This folder holds the data, 34,512 Lean modules in 221 compressed files,
together 71,931 MB. The files `Search-….tar.xz`, `ExceptionalSearch-….tar.xz`, `Trees-….tar.xz`,
`MoreTrees-….tar.xz` and `SmallTrees-….tar.xz`, 71.7 GB, are too large for the repository. They are
the 202 files of its release `certificates`.

## Files

| Files | What they establish | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with 16 to 96 levels (files `T…`), and the same numbers in the packed forms that the certificates use (Section 4) | 78 | 1.0 | `N29.T64.cov`, `N29.CG16.ok` |
| [Degrees-1](Degrees-1.tar.xz), [Degrees-2](Degrees-2.tar.xz), [Degrees-3](Degrees-3.tar.xz) | Weights that depend on the degrees and on the position beside a few chosen vertices: a vertex of degree 3 has neighbours of large degree (files `Two…`, `Link…`, `Triple…`), and there are not two vertices of degree 9; the possible words of degrees around a vertex of degree 8 with their prices (files `Hub/…`), of degree 9 (`Nine/…`, `Gate9…`) and around two vertices of degree 8 (`Adj/…`, `GateA…`, `Gate88…`); prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`) (Sections 5, 9 and 10) | 766 | 56.7 | `N29.cases`, `N29.Opp.prices`, `N29.Hub.jW8` |
| [VertexStars-1](VertexStars-1.tar.xz) to [VertexStars-10](VertexStars-10.tar.xz) | Bounds for the cost of single stars, pairs of adjacent stars and stars with the stars of the neighbours, for all possible degrees, and the check of the three prices for the 54 searched classes and of the classes that the prices exclude (files `StarJ/…`, `StarW/…`) (Section 6) | 1,499 | 205.1 | `N29.StarJ.rowsF`, `N29.StarJ.rowsG` |
| `Search-1` to `Search-123` | The stored search. Each file `L/C…` treats a part of the search of one class of degrees, each file `L/E…` a part of the search from a vertex of degree 8. Every triangulation that the search leaves is in the list of 133,925 triangulations with degrees 4 to 7, or in the list of 2,293 with a vertex of degree 8 (Sections 6, 7 and 9) | 14,922 | 44223.7 | `N29.search`, `N29.search8` |
| [SearchTables](SearchTables.tar.xz) | The tables of the prices for each class (files `B/C…`), the lists of the triangulations (files `B/M…`), and the modules that put the parts of the search together (`L/X…`, `L/All`, `L/Search8`) (Sections 6 and 9) | 909 | 3.8 | `N29.search`, `N29.search8` |
| [NoFurtherPoint](NoFurtherPoint.tar.xz) | The proof that there are no 30 points at this distance: the degrees (`None/Small`), a vertex of degree 8 (`None/Eight`), the prices of the stars (`Star30/…`), the search (`B30/…`) and the trees of the 43 triangulations that it leaves (`None/T…`) (Section 5) | 88 | 10.6 | `N29.none30` |
| `ExceptionalSearch-1`, `ExceptionalSearch-2` | The searches from a vertex of degree 9 or from one of two vertices of degree 8 and from a neighbour of a vertex of degree 3 (files `Oct/…`) (Section 10) | 1,018 | 660.4 | `N29.search9`, `N29.search88`, `N29.Oct.search3` |
| [ExceptionalDegrees](ExceptionalDegrees.tar.xz) | The lists of the triangulations that these searches find, with the tests that all of them are triangulations (Section 10) | 16 | 0.01 | `N29.Oct.left` |
| [Exclusion](Exclusion.tar.xz) | The theorems that exclude the triangulations of the two long lists, block by block, from the certificates in the other files (Sections 9 and 11) | 378 | 0.6 | `N29.goodL`, `N29.outEL` |
| `SmallTrees-1` to `SmallTrees-6` | The triangulations that need one certificate or a small tree of boxes, many in one file (files `S/K…`), and one theorem for each of them (files `S/E…`) (Sections 9 and 11) | 2,022 | 1975.8 | `N29.goodL` |
| `Trees-1` to `Trees-60` | The certificates of the triangulations with a larger tree of boxes. A file `R<number>M` holds the triangulation, the files `Tr/R<number>P…` or `R<number>_…` the certificates of parts of its tree, and the file `R<number>` puts the parts together. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (files `R0`, `R0T` and `CuJ0/…`), and so do those of the triangulations 26018 and 22, which differ from the first one by one and two exchanged diagonals (files `Cu26018/…` and `Cu22/…`) (Sections 9, 11 and 12) | 11,496 | 21068.4 | `N29.R0.near`, `N29.R26018.good`, `N29.R143.out` |
| `MoreTrees-1` to `MoreTrees-11` | The same for the triangulations 7 and 29, whose trees may also end in a few small boxes that are treated with polynomials of degree three. The box of the triangulation 29 (files `Cu29/…`) and three boxes of the triangulation 7 (files `Cu7d/…`) contain no configuration. The triangulation 7 differs from the first triangulation by one exchanged diagonal, and its fourth box leads to the neighbourhood of the best configuration (files `Cu7/…`). The trees of the triangulations 28 and 210 and twenty files with small trees (`S/K…`, `S/E…`) are here, too (Sections 11 and 12) | 1,315 | 3724.4 | `N29.R29.out`, `N29.R7.good`, `N29.Cu29.dead` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate (`LocData`, files `LocK…`), and the table of the numbers of the best configuration (`RefD`) (Sections 12 and 14) | 5 | 0.03 | `N29.local_unique` |

The 202 files of the release belong into this folder. The command

```sh
gh release download certificates --dir Certificates
```

of the GitHub command line program, given in the root of the repository, loads them; they can also
be loaded by hand from the page of the release. [RELEASE.sha256](RELEASE.sha256) lists their
SHA-256, and `unpack.py` compares them with this list before it reads them.

The third column gives the number of modules, the fourth the size of the files. The modules have
96,596 MB in unpacked form. The theorems are in the modules of the archives or in the modules of
[LeanCode/N29](../LeanCode/N29) that import them.

## The modules

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an
alphabet of 64 characters (`packed "…"`, `packedB "…"`), definitions that arrange them, and theorems
of the form `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a
checker on the data. Almost all of these modules were written by programs. Their headers often name
the program; the programs are not part of this repository, and nothing in the verification depends
on them: Lean checks the modules as they are.

## The form of the files

All files are archives of modules (`tar.xz`). The numbers in the modules are stored in a compact
form already, with 6 bits in each character, so that the archives have about three quarters of the
size of the modules.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N29](../LeanCode/N29). From the root of
the repository:

```sh
gh release download certificates --dir Certificates
python3 unpack.py
```

This writes the modules and then compares every Lean module below `LeanCode` with
[MANIFEST.sha256](MANIFEST.sha256). The manifest lists the SHA-256 of the 35,063 modules of the two
libraries, of a data module in its unpacked form. `python3 unpack.py --check` only compares the
modules, and `python3 unpack.py --clean` removes the unpacked modules again. It needs Python 3 and
takes ten minutes on sixteen processors.
