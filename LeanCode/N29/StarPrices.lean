import N29.StarJ.Tabs
import N29.StarJ.OppH
import N29.Opp
import Tammes.StarPrice4
import N29.StarJ.C00
import N29.StarJ.C01
import N29.StarJ.C02
import N29.StarJ.C03
import N29.StarJ.C04
import N29.StarJ.C05
import N29.StarJ.C06
import N29.StarJ.C07
import N29.StarJ.C08
import N29.StarJ.C09
import N29.StarJ.C10
import N29.StarJ.C11
import N29.StarJ.C12
import N29.StarJ.C13
import N29.StarJ.C14
import N29.StarJ.C15
import N29.StarJ.C16
import N29.StarJ.C17
import N29.StarJ.C18
import N29.StarJ.C19
import N29.StarJ.C20
import N29.StarJ.C21
import N29.StarJ.C22
import N29.StarJ.C23
import N29.StarJ.C24
import N29.StarJ.C25
import N29.StarJ.C26
import N29.StarJ.C27
import N29.StarJ.C28
import N29.StarJ.C29
import N29.StarJ.C30
import N29.StarJ.C31
import N29.StarJ.C32
import N29.StarJ.C33
import N29.StarJ.C34
import N29.StarJ.C35
import N29.StarJ.C36
import N29.StarJ.C37
import N29.StarJ.C38
import N29.StarJ.C39
import N29.StarJ.C40
import N29.StarJ.C41
import N29.StarJ.C42
import N29.StarJ.C43
import N29.StarJ.C44
import N29.StarJ.C45
import N29.StarJ.C46
import N29.StarJ.C47
import N29.StarJ.C48
import N29.StarJ.C49
import N29.StarJ.C50
import N29.StarJ.C51
import N29.StarJ.C52
import N29.StarJ.C53
import N29.StarJ.C54
import N29.StarJ.C55
import N29.StarJ.C56
import N29.StarJ.C57
import N29.StarJ.C58
import N29.StarJ.C59
import N29.StarJ.C60
import N29.StarJ.C61
import N29.StarJ.C62
import N29.StarJ.C63
import N29.StarJ.C64
import N29.StarJ.C65
import N29.StarJ.C66
import N29.StarJ.C67
import N29.StarJ.C68
import N29.StarJ.C69
import N29.StarJ.C70
import N29.StarJ.C71
import N29.StarJ.C72
import N29.StarJ.C73
import N29.StarJ.C74
import N29.StarJ.C75
import N29.StarJ.C76
import N29.StarJ.C77
import N29.StarJ.C78
import N29.StarJ.C79
import N29.StarJ.C80
import N29.StarJ.C81
import N29.StarJ.C82
import N29.StarJ.C83
import N29.StarJ.C84
import N29.StarJ.C86
import N29.StarJ.C87
import N29.StarJ.C88
import N29.StarJ.C89
import N29.StarJ.C90
import N29.StarJ.C91
import N29.StarJ.C92
import N29.StarJ.C93
import N29.StarJ.C95
import N29.StarJ.C96
import N29.StarJ.C97
import N29.StarJ.C98
import N29.StarJ.C99
import N29.StarJ.C103
import N29.StarJ.C104

/-! # The prices of the stars for 29 points (worker E, written by work/e/w29/clsj.py)

For each class of numbers of degrees that is searched, `N29.StarJ.C<i>.s1`, `s2`, `s3`: the three tables `X1`, `X2`, `X3` of N29/StarJ/T<i>.lean are prices of stars (`StarsP`) for every hull.
`X1`: ordinary and weighted prices of stars in one inequality (`Tammes.Join.slack`), `X2`, `X3`: shares of the tiles. `none`: the prices exclude the other classes. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace N29
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK

theorem geo (Y : Fin 29 → V) (T : Atlas 29) (R g : Fin 29 → Fin 29 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

namespace StarJ
theorem prices2 (T : Atlas 29) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = Q2 := by decide +kernel
  rw [← e]; exact Opp.prices H s
def W3 (d : ℕ) : ℤ := 3 * OppH.V d
theorem prices3 (T : Atlas 29) (G : Tammes.Star.Geo c0 T) : Prices4 T W3 (gM4 Q3) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  exact scale4 3 (OppH.prices H s) (fun i _ => by unfold W3; norm_num) (by decide +kernel)

theorem C00.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C00.X1 [0, 12, 17, 0] := Join.slack (C := C00.C) tabs le_rfl C00.fin C00.words
theorem C00.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C00.X2 [0, 12, 17, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C00.sy2 C00.fc2 C00.sc2 (by decide +kernel)
theorem C00.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C00.X3 [0, 12, 17, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C00.sy3 C00.fc3 C00.sc3 (by decide +kernel)
theorem C01.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C01.X1 [0, 13, 15, 1] := Join.slack (C := C01.C) tabs le_rfl C01.fin C01.words
theorem C01.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C01.X2 [0, 13, 15, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C01.sy2 C01.fc2 C01.sc2 (by decide +kernel)
theorem C01.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C01.X3 [0, 13, 15, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C01.sy3 C01.fc3 C01.sc3 (by decide +kernel)
theorem C02.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C02.X1 [0, 14, 13, 2] := Join.slack (C := C02.C) tabs le_rfl C02.fin C02.words
theorem C02.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C02.X2 [0, 14, 13, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C02.sy2 C02.fc2 C02.sc2 (by decide +kernel)
theorem C02.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C02.X3 [0, 14, 13, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C02.sy3 C02.fc3 C02.sc3 (by decide +kernel)
theorem C03.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C03.X1 [0, 15, 11, 3] := Join.slack (C := C03.C) tabs le_rfl C03.fin C03.words
theorem C03.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C03.X2 [0, 15, 11, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C03.sy2 C03.fc2 C03.sc2 (by decide +kernel)
theorem C03.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C03.X3 [0, 15, 11, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C03.sy3 C03.fc3 C03.sc3 (by decide +kernel)
theorem C04.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C04.X1 [0, 16, 9, 4] := Join.slack (C := C04.C) tabs le_rfl C04.fin C04.words
theorem C04.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C04.X2 [0, 16, 9, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C04.sy2 C04.fc2 C04.sc2 (by decide +kernel)
theorem C04.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C04.X3 [0, 16, 9, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C04.sy3 C04.fc3 C04.sc3 (by decide +kernel)
theorem C05.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C05.X1 [0, 17, 7, 5] := Join.slack (C := C05.C) tabs le_rfl C05.fin C05.words
theorem C05.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C05.X2 [0, 17, 7, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C05.sy2 C05.fc2 C05.sc2 (by decide +kernel)
theorem C05.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C05.X3 [0, 17, 7, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C05.sy3 C05.fc3 C05.sc3 (by decide +kernel)
theorem C06.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C06.X1 [0, 18, 5, 6] := Join.slack (C := C06.C) tabs le_rfl C06.fin C06.words
theorem C06.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C06.X2 [0, 18, 5, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C06.sy2 C06.fc2 C06.sc2 (by decide +kernel)
theorem C06.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C06.X3 [0, 18, 5, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C06.sy3 C06.fc3 C06.sc3 (by decide +kernel)
theorem C07.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C07.X1 [0, 19, 3, 7] := Join.slack (C := C07.C) tabs le_rfl C07.fin C07.words
theorem C07.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C07.X2 [0, 19, 3, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C07.sy2 C07.fc2 C07.sc2 (by decide +kernel)
theorem C07.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C07.X3 [0, 19, 3, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C07.sy3 C07.fc3 C07.sc3 (by decide +kernel)
theorem C09.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C09.X1 [1, 10, 18, 0] := Join.slack (C := C09.C) tabs le_rfl C09.fin C09.words
theorem C09.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C09.X2 [1, 10, 18, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C09.sy2 C09.fc2 C09.sc2 (by decide +kernel)
theorem C09.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C09.X3 [1, 10, 18, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C09.sy3 C09.fc3 C09.sc3 (by decide +kernel)
theorem C10.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C10.X1 [1, 11, 16, 1] := Join.slack (C := C10.C) tabs le_rfl C10.fin C10.words
theorem C10.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C10.X2 [1, 11, 16, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C10.sy2 C10.fc2 C10.sc2 (by decide +kernel)
theorem C10.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C10.X3 [1, 11, 16, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C10.sy3 C10.fc3 C10.sc3 (by decide +kernel)
theorem C11.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C11.X1 [1, 12, 14, 2] := Join.slack (C := C11.C) tabs le_rfl C11.fin C11.words
theorem C11.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C11.X2 [1, 12, 14, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C11.sy2 C11.fc2 C11.sc2 (by decide +kernel)
theorem C11.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C11.X3 [1, 12, 14, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C11.sy3 C11.fc3 C11.sc3 (by decide +kernel)
theorem C12.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C12.X1 [1, 13, 12, 3] := Join.slack (C := C12.C) tabs le_rfl C12.fin C12.words
theorem C12.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C12.X2 [1, 13, 12, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C12.sy2 C12.fc2 C12.sc2 (by decide +kernel)
theorem C12.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C12.X3 [1, 13, 12, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C12.sy3 C12.fc3 C12.sc3 (by decide +kernel)
theorem C13.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C13.X1 [1, 14, 10, 4] := Join.slack (C := C13.C) tabs le_rfl C13.fin C13.words
theorem C13.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C13.X2 [1, 14, 10, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C13.sy2 C13.fc2 C13.sc2 (by decide +kernel)
theorem C13.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C13.X3 [1, 14, 10, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C13.sy3 C13.fc3 C13.sc3 (by decide +kernel)
theorem C14.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C14.X1 [1, 15, 8, 5] := Join.slack (C := C14.C) tabs le_rfl C14.fin C14.words
theorem C14.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C14.X2 [1, 15, 8, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C14.sy2 C14.fc2 C14.sc2 (by decide +kernel)
theorem C14.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C14.X3 [1, 15, 8, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C14.sy3 C14.fc3 C14.sc3 (by decide +kernel)
theorem C15.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C15.X1 [1, 16, 6, 6] := Join.slack (C := C15.C) tabs le_rfl C15.fin C15.words
theorem C15.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C15.X2 [1, 16, 6, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C15.sy2 C15.fc2 C15.sc2 (by decide +kernel)
theorem C15.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C15.X3 [1, 16, 6, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C15.sy3 C15.fc3 C15.sc3 (by decide +kernel)
theorem C16.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C16.X1 [1, 17, 4, 7] := Join.slack (C := C16.C) tabs le_rfl C16.fin C16.words
theorem C16.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C16.X2 [1, 17, 4, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C16.sy2 C16.fc2 C16.sc2 (by decide +kernel)
theorem C16.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C16.X3 [1, 17, 4, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C16.sy3 C16.fc3 C16.sc3 (by decide +kernel)
theorem C19.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C19.X1 [2, 8, 19, 0] := Join.slack (C := C19.C) tabs le_rfl C19.fin C19.words
theorem C19.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C19.X2 [2, 8, 19, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C19.sy2 C19.fc2 C19.sc2 (by decide +kernel)
theorem C19.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C19.X3 [2, 8, 19, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C19.sy3 C19.fc3 C19.sc3 (by decide +kernel)
theorem C20.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C20.X1 [2, 9, 17, 1] := Join.slack (C := C20.C) tabs le_rfl C20.fin C20.words
theorem C20.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C20.X2 [2, 9, 17, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C20.sy2 C20.fc2 C20.sc2 (by decide +kernel)
theorem C20.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C20.X3 [2, 9, 17, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C20.sy3 C20.fc3 C20.sc3 (by decide +kernel)
theorem C21.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C21.X1 [2, 10, 15, 2] := Join.slack (C := C21.C) tabs le_rfl C21.fin C21.words
theorem C21.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C21.X2 [2, 10, 15, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C21.sy2 C21.fc2 C21.sc2 (by decide +kernel)
theorem C21.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C21.X3 [2, 10, 15, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C21.sy3 C21.fc3 C21.sc3 (by decide +kernel)
theorem C22.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C22.X1 [2, 11, 13, 3] := Join.slack (C := C22.C) tabs le_rfl C22.fin C22.words
theorem C22.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C22.X2 [2, 11, 13, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C22.sy2 C22.fc2 C22.sc2 (by decide +kernel)
theorem C22.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C22.X3 [2, 11, 13, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C22.sy3 C22.fc3 C22.sc3 (by decide +kernel)
theorem C23.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C23.X1 [2, 12, 11, 4] := Join.slack (C := C23.C) tabs le_rfl C23.fin C23.words
theorem C23.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C23.X2 [2, 12, 11, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C23.sy2 C23.fc2 C23.sc2 (by decide +kernel)
theorem C23.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C23.X3 [2, 12, 11, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C23.sy3 C23.fc3 C23.sc3 (by decide +kernel)
theorem C24.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C24.X1 [2, 13, 9, 5] := Join.slack (C := C24.C) tabs le_rfl C24.fin C24.words
theorem C24.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C24.X2 [2, 13, 9, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C24.sy2 C24.fc2 C24.sc2 (by decide +kernel)
theorem C24.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C24.X3 [2, 13, 9, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C24.sy3 C24.fc3 C24.sc3 (by decide +kernel)
theorem C25.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C25.X1 [2, 14, 7, 6] := Join.slack (C := C25.C) tabs le_rfl C25.fin C25.words
theorem C25.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C25.X2 [2, 14, 7, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C25.sy2 C25.fc2 C25.sc2 (by decide +kernel)
theorem C25.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C25.X3 [2, 14, 7, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C25.sy3 C25.fc3 C25.sc3 (by decide +kernel)
theorem C26.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C26.X1 [2, 15, 5, 7] := Join.slack (C := C26.C) tabs le_rfl C26.fin C26.words
theorem C26.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C26.X2 [2, 15, 5, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C26.sy2 C26.fc2 C26.sc2 (by decide +kernel)
theorem C26.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C26.X3 [2, 15, 5, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C26.sy3 C26.fc3 C26.sc3 (by decide +kernel)
theorem C29.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C29.X1 [3, 6, 20, 0] := Join.slack (C := C29.C) tabs le_rfl C29.fin C29.words
theorem C29.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C29.X2 [3, 6, 20, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C29.sy2 C29.fc2 C29.sc2 (by decide +kernel)
theorem C29.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C29.X3 [3, 6, 20, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C29.sy3 C29.fc3 C29.sc3 (by decide +kernel)
theorem C30.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C30.X1 [3, 7, 18, 1] := Join.slack (C := C30.C) tabs le_rfl C30.fin C30.words
theorem C30.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C30.X2 [3, 7, 18, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C30.sy2 C30.fc2 C30.sc2 (by decide +kernel)
theorem C30.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C30.X3 [3, 7, 18, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C30.sy3 C30.fc3 C30.sc3 (by decide +kernel)
theorem C31.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C31.X1 [3, 8, 16, 2] := Join.slack (C := C31.C) tabs le_rfl C31.fin C31.words
theorem C31.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C31.X2 [3, 8, 16, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C31.sy2 C31.fc2 C31.sc2 (by decide +kernel)
theorem C31.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C31.X3 [3, 8, 16, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C31.sy3 C31.fc3 C31.sc3 (by decide +kernel)
theorem C32.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C32.X1 [3, 9, 14, 3] := Join.slack (C := C32.C) tabs le_rfl C32.fin C32.words
theorem C32.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C32.X2 [3, 9, 14, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C32.sy2 C32.fc2 C32.sc2 (by decide +kernel)
theorem C32.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C32.X3 [3, 9, 14, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C32.sy3 C32.fc3 C32.sc3 (by decide +kernel)
theorem C33.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C33.X1 [3, 10, 12, 4] := Join.slack (C := C33.C) tabs le_rfl C33.fin C33.words
theorem C33.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C33.X2 [3, 10, 12, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C33.sy2 C33.fc2 C33.sc2 (by decide +kernel)
theorem C33.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C33.X3 [3, 10, 12, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C33.sy3 C33.fc3 C33.sc3 (by decide +kernel)
theorem C34.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C34.X1 [3, 11, 10, 5] := Join.slack (C := C34.C) tabs le_rfl C34.fin C34.words
theorem C34.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C34.X2 [3, 11, 10, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C34.sy2 C34.fc2 C34.sc2 (by decide +kernel)
theorem C34.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C34.X3 [3, 11, 10, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C34.sy3 C34.fc3 C34.sc3 (by decide +kernel)
theorem C35.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C35.X1 [3, 12, 8, 6] := Join.slack (C := C35.C) tabs le_rfl C35.fin C35.words
theorem C35.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C35.X2 [3, 12, 8, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C35.sy2 C35.fc2 C35.sc2 (by decide +kernel)
theorem C35.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C35.X3 [3, 12, 8, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C35.sy3 C35.fc3 C35.sc3 (by decide +kernel)
theorem C36.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C36.X1 [3, 13, 6, 7] := Join.slack (C := C36.C) tabs le_rfl C36.fin C36.words
theorem C36.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C36.X2 [3, 13, 6, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C36.sy2 C36.fc2 C36.sc2 (by decide +kernel)
theorem C36.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C36.X3 [3, 13, 6, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C36.sy3 C36.fc3 C36.sc3 (by decide +kernel)
theorem C40.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C40.X1 [4, 4, 21, 0] := Join.slack (C := C40.C) tabs le_rfl C40.fin C40.words
theorem C40.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C40.X2 [4, 4, 21, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C40.sy2 C40.fc2 C40.sc2 (by decide +kernel)
theorem C40.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C40.X3 [4, 4, 21, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C40.sy3 C40.fc3 C40.sc3 (by decide +kernel)
theorem C41.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C41.X1 [4, 5, 19, 1] := Join.slack (C := C41.C) tabs le_rfl C41.fin C41.words
theorem C41.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C41.X2 [4, 5, 19, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C41.sy2 C41.fc2 C41.sc2 (by decide +kernel)
theorem C41.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C41.X3 [4, 5, 19, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C41.sy3 C41.fc3 C41.sc3 (by decide +kernel)
theorem C42.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C42.X1 [4, 6, 17, 2] := Join.slack (C := C42.C) tabs le_rfl C42.fin C42.words
theorem C42.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C42.X2 [4, 6, 17, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C42.sy2 C42.fc2 C42.sc2 (by decide +kernel)
theorem C42.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C42.X3 [4, 6, 17, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C42.sy3 C42.fc3 C42.sc3 (by decide +kernel)
theorem C43.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C43.X1 [4, 7, 15, 3] := Join.slack (C := C43.C) tabs le_rfl C43.fin C43.words
theorem C43.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C43.X2 [4, 7, 15, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C43.sy2 C43.fc2 C43.sc2 (by decide +kernel)
theorem C43.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C43.X3 [4, 7, 15, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C43.sy3 C43.fc3 C43.sc3 (by decide +kernel)
theorem C44.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C44.X1 [4, 8, 13, 4] := Join.slack (C := C44.C) tabs le_rfl C44.fin C44.words
theorem C44.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C44.X2 [4, 8, 13, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C44.sy2 C44.fc2 C44.sc2 (by decide +kernel)
theorem C44.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C44.X3 [4, 8, 13, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C44.sy3 C44.fc3 C44.sc3 (by decide +kernel)
theorem C45.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C45.X1 [4, 9, 11, 5] := Join.slack (C := C45.C) tabs le_rfl C45.fin C45.words
theorem C45.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C45.X2 [4, 9, 11, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C45.sy2 C45.fc2 C45.sc2 (by decide +kernel)
theorem C45.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C45.X3 [4, 9, 11, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C45.sy3 C45.fc3 C45.sc3 (by decide +kernel)
theorem C46.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C46.X1 [4, 10, 9, 6] := Join.slack (C := C46.C) tabs le_rfl C46.fin C46.words
theorem C46.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C46.X2 [4, 10, 9, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C46.sy2 C46.fc2 C46.sc2 (by decide +kernel)
theorem C46.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C46.X3 [4, 10, 9, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C46.sy3 C46.fc3 C46.sc3 (by decide +kernel)
theorem C47.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C47.X1 [4, 11, 7, 7] := Join.slack (C := C47.C) tabs le_rfl C47.fin C47.words
theorem C47.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C47.X2 [4, 11, 7, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C47.sy2 C47.fc2 C47.sc2 (by decide +kernel)
theorem C47.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C47.X3 [4, 11, 7, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C47.sy3 C47.fc3 C47.sc3 (by decide +kernel)
theorem C52.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C52.X1 [5, 3, 20, 1] := Join.slack (C := C52.C) tabs le_rfl C52.fin C52.words
theorem C52.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C52.X2 [5, 3, 20, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C52.sy2 C52.fc2 C52.sc2 (by decide +kernel)
theorem C52.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C52.X3 [5, 3, 20, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C52.sy3 C52.fc3 C52.sc3 (by decide +kernel)
theorem C53.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C53.X1 [5, 4, 18, 2] := Join.slack (C := C53.C) tabs le_rfl C53.fin C53.words
theorem C53.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C53.X2 [5, 4, 18, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C53.sy2 C53.fc2 C53.sc2 (by decide +kernel)
theorem C53.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C53.X3 [5, 4, 18, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C53.sy3 C53.fc3 C53.sc3 (by decide +kernel)
theorem C54.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C54.X1 [5, 5, 16, 3] := Join.slack (C := C54.C) tabs le_rfl C54.fin C54.words
theorem C54.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C54.X2 [5, 5, 16, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C54.sy2 C54.fc2 C54.sc2 (by decide +kernel)
theorem C54.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C54.X3 [5, 5, 16, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C54.sy3 C54.fc3 C54.sc3 (by decide +kernel)
theorem C55.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C55.X1 [5, 6, 14, 4] := Join.slack (C := C55.C) tabs le_rfl C55.fin C55.words
theorem C55.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C55.X2 [5, 6, 14, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C55.sy2 C55.fc2 C55.sc2 (by decide +kernel)
theorem C55.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C55.X3 [5, 6, 14, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C55.sy3 C55.fc3 C55.sc3 (by decide +kernel)
theorem C56.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C56.X1 [5, 7, 12, 5] := Join.slack (C := C56.C) tabs le_rfl C56.fin C56.words
theorem C56.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C56.X2 [5, 7, 12, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C56.sy2 C56.fc2 C56.sc2 (by decide +kernel)
theorem C56.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C56.X3 [5, 7, 12, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C56.sy3 C56.fc3 C56.sc3 (by decide +kernel)
theorem C57.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C57.X1 [5, 8, 10, 6] := Join.slack (C := C57.C) tabs le_rfl C57.fin C57.words
theorem C57.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C57.X2 [5, 8, 10, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C57.sy2 C57.fc2 C57.sc2 (by decide +kernel)
theorem C57.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C57.X3 [5, 8, 10, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C57.sy3 C57.fc3 C57.sc3 (by decide +kernel)
theorem C58.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C58.X1 [5, 9, 8, 7] := Join.slack (C := C58.C) tabs le_rfl C58.fin C58.words
theorem C58.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C58.X2 [5, 9, 8, 7] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C58.sy2 C58.fc2 C58.sc2 (by decide +kernel)
theorem C58.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C58.X3 [5, 9, 8, 7] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C58.sy3 C58.fc3 C58.sc3 (by decide +kernel)
theorem C65.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C65.X1 [6, 2, 19, 2] := Join.slack (C := C65.C) tabs le_rfl C65.fin C65.words
theorem C65.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C65.X2 [6, 2, 19, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C65.sy2 C65.fc2 C65.sc2 (by decide +kernel)
theorem C65.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C65.X3 [6, 2, 19, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C65.sy3 C65.fc3 C65.sc3 (by decide +kernel)
theorem C66.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C66.X1 [6, 3, 17, 3] := Join.slack (C := C66.C) tabs le_rfl C66.fin C66.words
theorem C66.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C66.X2 [6, 3, 17, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C66.sy2 C66.fc2 C66.sc2 (by decide +kernel)
theorem C66.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C66.X3 [6, 3, 17, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C66.sy3 C66.fc3 C66.sc3 (by decide +kernel)
theorem C67.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C67.X1 [6, 4, 15, 4] := Join.slack (C := C67.C) tabs le_rfl C67.fin C67.words
theorem C67.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C67.X2 [6, 4, 15, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C67.sy2 C67.fc2 C67.sc2 (by decide +kernel)
theorem C67.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C67.X3 [6, 4, 15, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C67.sy3 C67.fc3 C67.sc3 (by decide +kernel)
theorem C68.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C68.X1 [6, 5, 13, 5] := Join.slack (C := C68.C) tabs le_rfl C68.fin C68.words
theorem C68.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C68.X2 [6, 5, 13, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C68.sy2 C68.fc2 C68.sc2 (by decide +kernel)
theorem C68.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C68.X3 [6, 5, 13, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C68.sy3 C68.fc3 C68.sc3 (by decide +kernel)
theorem C69.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C69.X1 [6, 6, 11, 6] := Join.slack (C := C69.C) tabs le_rfl C69.fin C69.words
theorem C69.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C69.X2 [6, 6, 11, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C69.sy2 C69.fc2 C69.sc2 (by decide +kernel)
theorem C69.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C69.X3 [6, 6, 11, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C69.sy3 C69.fc3 C69.sc3 (by decide +kernel)
theorem C77.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C77.X1 [7, 2, 16, 4] := Join.slack (C := C77.C) tabs le_rfl C77.fin C77.words
theorem C77.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C77.X2 [7, 2, 16, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C77.sy2 C77.fc2 C77.sc2 (by decide +kernel)
theorem C77.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C77.X3 [7, 2, 16, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C77.sy3 C77.fc3 C77.sc3 (by decide +kernel)
theorem C78.s1 : StarsP (Tammes.Star.Geo (nv := 29) c0) C78.X1 [7, 3, 14, 5] := Join.slack (C := C78.C) tabs le_rfl C78.fin C78.words
theorem C78.s2 : StarsP (Tammes.Star.Geo (nv := 29) c0) C78.X2 [7, 3, 14, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C78.sy2 C78.fc2 C78.sc2 (by decide +kernel)
theorem C78.s3 : StarsP (Tammes.Star.Geo (nv := 29) c0) C78.X3 [7, 3, 14, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C78.sy3 C78.fc3 C78.sc3 (by decide +kernel)
end StarJ

/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 17, 0], [0, 13, 15, 1], [0, 14, 13, 2], [0, 15, 11, 3], [0, 16, 9, 4], [0, 17, 7, 5], [0, 18, 5, 6], [0, 19, 3, 7], [1, 10, 18, 0], [1, 11, 16, 1], [1, 12, 14, 2], [1, 13, 12, 3], [1, 14, 10, 4], [1, 15, 8, 5], [1, 16, 6, 6], [1, 17, 4, 7], [2, 8, 19, 0], [2, 9, 17, 1], [2, 10, 15, 2], [2, 11, 13, 3], [2, 12, 11, 4], [2, 13, 9, 5], [2, 14, 7, 6], [2, 15, 5, 7], [3, 6, 20, 0], [3, 7, 18, 1], [3, 8, 16, 2], [3, 9, 14, 3], [3, 10, 12, 4], [3, 11, 10, 5], [3, 12, 8, 6], [3, 13, 6, 7], [4, 4, 21, 0], [4, 5, 19, 1], [4, 6, 17, 2], [4, 7, 15, 3], [4, 8, 13, 4], [4, 9, 11, 5], [4, 10, 9, 6], [4, 11, 7, 7], [5, 3, 20, 1], [5, 4, 18, 2], [5, 5, 16, 3], [5, 6, 14, 4], [5, 7, 12, 5], [5, 8, 10, 6], [5, 9, 8, 7], [6, 2, 19, 2], [6, 3, 17, 3], [6, 4, 15, 4], [6, 5, 13, 5], [6, 6, 11, 6], [7, 2, 16, 4], [7, 3, 14, 5]]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[0, 20, 1, 8], [1, 18, 2, 8], [1, 19, 0, 9], [2, 16, 3, 8], [2, 17, 1, 9], [3, 14, 4, 8], [3, 15, 2, 9], [3, 16, 0, 10], [4, 12, 5, 8], [4, 13, 3, 9], [4, 14, 1, 10], [5, 2, 22, 0], [5, 10, 6, 8], [5, 11, 4, 9], [5, 12, 2, 10], [5, 13, 0, 11], [6, 0, 23, 0], [6, 1, 21, 1], [6, 7, 9, 7], [6, 8, 7, 8], [6, 9, 5, 9], [6, 10, 3, 10], [6, 11, 1, 11], [7, 0, 20, 2], [7, 1, 18, 3], [7, 4, 12, 6], [7, 5, 10, 7], [7, 6, 8, 8], [7, 7, 6, 9], [7, 8, 4, 10], [7, 9, 2, 11], [7, 10, 0, 12], [8, 0, 17, 4], [8, 1, 15, 5], [8, 2, 13, 6], [8, 3, 11, 7], [8, 4, 9, 8], [8, 5, 7, 9], [8, 6, 5, 10], [8, 7, 3, 11], [8, 8, 1, 12], [9, 0, 14, 6], [9, 1, 12, 7], [9, 2, 10, 8], [9, 3, 8, 9], [9, 4, 6, 10], [9, 5, 4, 11], [9, 6, 2, 12], [9, 7, 0, 13], [10, 0, 11, 8], [10, 1, 9, 9], [10, 2, 7, 10], [10, 3, 5, 11], [10, 4, 3, 12], [10, 5, 1, 13], [11, 0, 8, 10], [11, 1, 6, 11], [11, 2, 4, 12], [11, 3, 2, 13], [11, 4, 0, 14], [12, 0, 5, 12], [12, 1, 3, 13], [12, 2, 1, 14], [13, 0, 2, 14], [13, 1, 0, 15]]

theorem classes_all : ∀ a b c d, a + b + c + d = 29 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 13 := by omega
  have hd : d ≤ 15 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 29 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide

/-- the prices of the stars exclude the other classes -/
theorem none : ∀ N ∈ rest, ∀ T : Atlas 29, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Join.none (C := StarJ.C08.C) StarJ.tabs le_rfl StarJ.C08.fin rfl StarJ.C08.words r reg n G
  · exact Join.none (C := StarJ.C17.C) StarJ.tabs le_rfl StarJ.C17.fin rfl StarJ.C17.words r reg n G
  · exact Join.none (C := StarJ.C18.C) StarJ.tabs le_rfl StarJ.C18.fin rfl StarJ.C18.words r reg n G
  · exact Join.none (C := StarJ.C27.C) StarJ.tabs le_rfl StarJ.C27.fin rfl StarJ.C27.words r reg n G
  · exact Join.none (C := StarJ.C28.C) StarJ.tabs le_rfl StarJ.C28.fin rfl StarJ.C28.words r reg n G
  · exact Join.none (C := StarJ.C37.C) StarJ.tabs le_rfl StarJ.C37.fin rfl StarJ.C37.words r reg n G
  · exact Join.none (C := StarJ.C38.C) StarJ.tabs le_rfl StarJ.C38.fin rfl StarJ.C38.words r reg n G
  · exact Join.none (C := StarJ.C39.C) StarJ.tabs le_rfl StarJ.C39.fin rfl StarJ.C39.words r reg n G
  · exact Join.none (C := StarJ.C48.C) StarJ.tabs le_rfl StarJ.C48.fin rfl StarJ.C48.words r reg n G
  · exact Join.none (C := StarJ.C49.C) StarJ.tabs le_rfl StarJ.C49.fin rfl StarJ.C49.words r reg n G
  · exact Join.none (C := StarJ.C50.C) StarJ.tabs le_rfl StarJ.C50.fin rfl StarJ.C50.words r reg n G
  · exact Join.none (C := StarJ.C51.C) StarJ.tabs le_rfl StarJ.C51.fin rfl StarJ.C51.words r reg n G
  · exact Join.none (C := StarJ.C59.C) StarJ.tabs le_rfl StarJ.C59.fin rfl StarJ.C59.words r reg n G
  · exact Join.none (C := StarJ.C60.C) StarJ.tabs le_rfl StarJ.C60.fin rfl StarJ.C60.words r reg n G
  · exact Join.none (C := StarJ.C61.C) StarJ.tabs le_rfl StarJ.C61.fin rfl StarJ.C61.words r reg n G
  · exact Join.none (C := StarJ.C62.C) StarJ.tabs le_rfl StarJ.C62.fin rfl StarJ.C62.words r reg n G
  · exact Join.none (C := StarJ.C63.C) StarJ.tabs le_rfl StarJ.C63.fin rfl StarJ.C63.words r reg n G
  · exact Join.none (C := StarJ.C64.C) StarJ.tabs le_rfl StarJ.C64.fin rfl StarJ.C64.words r reg n G
  · exact Join.none (C := StarJ.C70.C) StarJ.tabs le_rfl StarJ.C70.fin rfl StarJ.C70.words r reg n G
  · exact Join.none (C := StarJ.C71.C) StarJ.tabs le_rfl StarJ.C71.fin rfl StarJ.C71.words r reg n G
  · exact Join.none (C := StarJ.C72.C) StarJ.tabs le_rfl StarJ.C72.fin rfl StarJ.C72.words r reg n G
  · exact Join.none (C := StarJ.C73.C) StarJ.tabs le_rfl StarJ.C73.fin rfl StarJ.C73.words r reg n G
  · exact Join.none (C := StarJ.C74.C) StarJ.tabs le_rfl StarJ.C74.fin rfl StarJ.C74.words r reg n G
  · exact Join.none (C := StarJ.C75.C) StarJ.tabs le_rfl StarJ.C75.fin rfl StarJ.C75.words r reg n G
  · exact Join.none (C := StarJ.C76.C) StarJ.tabs le_rfl StarJ.C76.fin rfl StarJ.C76.words r reg n G
  · exact Join.none (C := StarJ.C79.C) StarJ.tabs le_rfl StarJ.C79.fin rfl StarJ.C79.words r reg n G
  · exact Join.none (C := StarJ.C80.C) StarJ.tabs le_rfl StarJ.C80.fin rfl StarJ.C80.words r reg n G
  · exact Join.none (C := StarJ.C81.C) StarJ.tabs le_rfl StarJ.C81.fin rfl StarJ.C81.words r reg n G
  · exact Join.none (C := StarJ.C82.C) StarJ.tabs le_rfl StarJ.C82.fin rfl StarJ.C82.words r reg n G
  · exact Join.none (C := StarJ.C83.C) StarJ.tabs le_rfl StarJ.C83.fin rfl StarJ.C83.words r reg n G
  · exact Join.none (C := StarJ.C84.C) StarJ.tabs le_rfl StarJ.C84.fin rfl StarJ.C84.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 260596427) (by decide +kernel) reg n G
  · exact Join.none (C := StarJ.C86.C) StarJ.tabs le_rfl StarJ.C86.fin rfl StarJ.C86.words r reg n G
  · exact Join.none (C := StarJ.C87.C) StarJ.tabs le_rfl StarJ.C87.fin rfl StarJ.C87.words r reg n G
  · exact Join.none (C := StarJ.C88.C) StarJ.tabs le_rfl StarJ.C88.fin rfl StarJ.C88.words r reg n G
  · exact Join.none (C := StarJ.C89.C) StarJ.tabs le_rfl StarJ.C89.fin rfl StarJ.C89.words r reg n G
  · exact Join.none (C := StarJ.C90.C) StarJ.tabs le_rfl StarJ.C90.fin rfl StarJ.C90.words r reg n G
  · exact Join.none (C := StarJ.C91.C) StarJ.tabs le_rfl StarJ.C91.fin rfl StarJ.C91.words r reg n G
  · exact Join.none (C := StarJ.C92.C) StarJ.tabs le_rfl StarJ.C92.fin rfl StarJ.C92.words r reg n G
  · exact Join.none (C := StarJ.C93.C) StarJ.tabs le_rfl StarJ.C93.fin rfl StarJ.C93.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 91966124) (by decide +kernel) reg n G
  · exact Join.none (C := StarJ.C95.C) StarJ.tabs le_rfl StarJ.C95.fin rfl StarJ.C95.words r reg n G
  · exact Join.none (C := StarJ.C96.C) StarJ.tabs le_rfl StarJ.C96.fin rfl StarJ.C96.words r reg n G
  · exact Join.none (C := StarJ.C97.C) StarJ.tabs le_rfl StarJ.C97.fin rfl StarJ.C97.words r reg n G
  · exact Join.none (C := StarJ.C98.C) StarJ.tabs le_rfl StarJ.C98.fin rfl StarJ.C98.words r reg n G
  · exact Join.none (C := StarJ.C99.C) StarJ.tabs le_rfl StarJ.C99.fin rfl StarJ.C99.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 204056221) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Join.none (C := StarJ.C103.C) StarJ.tabs le_rfl StarJ.C103.fin rfl StarJ.C103.words r reg n G
  · exact Join.none (C := StarJ.C104.C) StarJ.tabs le_rfl StarJ.C104.fin rfl StarJ.C104.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 316146318) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 35425917) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 147516015) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G

end N29
end
