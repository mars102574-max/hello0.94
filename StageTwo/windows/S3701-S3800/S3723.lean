import Direct300.Schedule

namespace Direct300.S3723

def slice : Slice := ⟨13300042407, 13303449792, 43336911076, 43348556085, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212962 := by decide +kernel

def plan : Schedule 13300042407 13303449792 43336911076 43348556085 :=
  .leaf slice bounds.1

end Direct300.S3723
