import Direct300.Schedule

namespace Direct300.S3793

def slice : Slice := ⟨13538461870, 13541866439, 44152061736, 44163706746, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212786 := by decide +kernel

def plan : Schedule 13538461870 13541866439 44152061736 44163706746 :=
  .leaf slice bounds.1

end Direct300.S3793
