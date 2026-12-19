import Direct300.Schedule

namespace Direct300.S3451

def slice : Slice := ⟨12371682820, 12375101724, 40169468514, 40181113523, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213682 := by decide +kernel

def plan : Schedule 12371682820 12375101724 40169468514 40181113523 :=
  .leaf slice bounds.1

end Direct300.S3451
