import Direct300.Schedule

namespace Direct300.S3895

def slice : Slice := ⟨13885524655, 13888925218, 45339852701, 45351497707, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212536 := by decide +kernel

def plan : Schedule 13885524655 13888925218 45339852701 45351497707 :=
  .leaf slice bounds.1

end Direct300.S3895
