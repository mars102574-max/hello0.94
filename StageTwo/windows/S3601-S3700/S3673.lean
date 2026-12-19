import Direct300.Schedule

namespace Direct300.S3673

def slice : Slice := ⟨13129621061, 13133030493, 42754660606, 42766305614, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213090 := by decide +kernel

def plan : Schedule 13129621061 13133030493 42754660606 42766305614 :=
  .leaf slice bounds.1

end Direct300.S3673
