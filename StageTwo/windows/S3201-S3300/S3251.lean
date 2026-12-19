import Direct300.Schedule

namespace Direct300.S3251

def slice : Slice := ⟨11686995471, 11690423494, 37840466626, 37852111638, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214252 := by decide +kernel

def plan : Schedule 11686995471 11690423494 37840466626 37852111638 :=
  .leaf slice bounds.1

end Direct300.S3251
