import Direct300.Schedule

namespace Direct300.S3710

def slice : Slice := ⟨13255742695, 13259150609, 43185525956, 43197170962, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212995 := by decide +kernel

def plan : Schedule 13255742695 13259150609 43185525956 43197170962 :=
  .leaf slice bounds.1

end Direct300.S3710
