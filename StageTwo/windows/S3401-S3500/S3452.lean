import Direct300.Schedule

namespace Direct300.S3452

def slice : Slice := ⟨12375101724, 12378520584, 40181113523, 40192758532, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213679 := by decide +kernel

def plan : Schedule 12375101724 12378520584 40181113523 40192758532 :=
  .leaf slice bounds.1

end Direct300.S3452
