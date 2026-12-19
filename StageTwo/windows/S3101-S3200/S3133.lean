import Direct300.Schedule

namespace Direct300.S3133

def slice : Slice := ⟨11282153664, 11285587357, 36466355515, 36478000524, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214606 := by decide +kernel

def plan : Schedule 11282153664 11285587357 36466355515 36478000524 :=
  .leaf slice bounds.1

end Direct300.S3133
