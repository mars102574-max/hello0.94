import Direct300.Schedule

namespace Direct300.S3250

def slice : Slice := ⟨11683567402, 11686995471, 37828821618, 37840466626, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214255 := by decide +kernel

def plan : Schedule 11683567402 11686995471 37828821618 37840466626 :=
  .leaf slice bounds.1

end Direct300.S3250
