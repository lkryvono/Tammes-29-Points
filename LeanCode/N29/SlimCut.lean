import Tammes.SlimPcuts
import N29.SlimK
import N29.CG16
import N29.CG32
import N29.StarJ.RowsJ
import N29.StarJ.Bud

/-! # The cuts of the search for 29 points are sound: fast PACK, ANGLE and JOINT with 16 and 32 levels (worker A)

`cutsP0`: no cut applies to a part of the triangulation of a hull. For cuts in a short form: `cutsP0.short` (Tammes/ShortCuts.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace N29.Cut
open Tammes Tammes.Big.C Tammes.StarK Hull27.Atlas

/-- the constants of JOINT belong to the table of the stars -/
theorem jof : JOf StarJ.F Jc := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem jt16 : JTab (Slim16.jointF StarJ.VF Jc CG16.G) StarJ.VF Jc CG16.G 16 T16.rows :=
  ⟨9, Slim16.B, [Sl.tb [] 0, Sl.tb [] 0], by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by rw [Slim16.jointF_eq]⟩
theorem jt32 : JTab (Slim32.jointF StarJ.VF Jc CG32.G) StarJ.VF Jc CG32.G 32 T32.rows :=
  ⟨11, Slim32.B, [Sl.tb [] 0, Sl.tb [] 0, Sl.tb [] 0, Sl.tb [] 0], by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by rw [Slim32.jointF_eq]⟩
theorem at16 : ATab (Slim16.angleF CG16.G) CG16.G 16 T16.rows :=
  ⟨9, Slim16.B, [Sl.tb [] 0, Sl.tb [] 0], by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by rw [Slim16.angleF_eq]⟩
theorem at32 : ATab (Slim32.angleF CG32.G) CG32.G 32 T32.rows :=
  ⟨11, Slim32.B, [Sl.tb [] 0, Sl.tb [] 0, Sl.tb [] 0, Sl.tb [] 0], by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by rw [Slim32.angleF_eq]⟩

theorem cutsS0 : Tammes.Big.W.Cuts KS0 (Tammes.Star.Geo (nv := 29) c0) := fun T I reg => by
  have e : KS0 = cutSk (Slim16.angleF CG16.G) (Slim32.angleF CG32.G) (Slim16.jointF StarJ.VF Jc CG16.G) (Slim32.jointF StarJ.VF Jc CG32.G) StarJ.VF 29 Jc.B := by unfold KS0; rw [cutSkF_eq]
  rw [e]; exact nocutsSk (by unfold c0; norm_num) (by unfold c0; norm_num) StarJ.rowsF StarJ.rowsJF jof (by decide) (by decide) (by decide) StarJ.budF CG16.ok CG32.ok at16 at32 jt16 jt32 I reg

/-- **No cut applies to a part of the triangulation of a hull with degrees 4 to 7.** -/
theorem cutsP0 : Tammes.Big.W.Cuts KP0 (Tammes.Star.Geo (nv := 29) c0) := cutsPl (by unfold c0; norm_num) StarJ.rowsF StarJ.budF cutsS0
end N29.Cut
end
