import Direct300.Schedule

namespace Direct300.S3461

def slice : Slice := ⟨12405869877, 12409288340, 40285918609, 40297563616, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213654 := by decide +kernel

def plan : Schedule 12405869877 12409288340 40285918609 40297563616 :=
  .leaf slice bounds.1

end Direct300.S3461
