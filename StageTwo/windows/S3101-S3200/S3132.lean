import Direct300.Schedule

namespace Direct300.S3132

def slice : Slice := ⟨11278719922, 11282153664, 36454710506, 36466355515, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214609 := by decide +kernel

def plan : Schedule 11278719922 11282153664 36454710506 36466355515 :=
  .leaf slice bounds.1

end Direct300.S3132
