import Direct300.Schedule

namespace Direct300.S3722

def slice : Slice := ⟨13296634981, 13300042407, 43325266067, 43336911076, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212965 := by decide +kernel

def plan : Schedule 13296634981 13300042407 43325266067 43336911076 :=
  .leaf slice bounds.1

end Direct300.S3722
