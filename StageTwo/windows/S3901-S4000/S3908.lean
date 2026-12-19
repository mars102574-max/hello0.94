import Direct300.Schedule

namespace Direct300.S3908

def slice : Slice := ⟨13929728971, 13933129033, 45491237821, 45502882831, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212504 := by decide +kernel

def plan : Schedule 13929728971 13933129033 45491237821 45502882831 :=
  .leaf slice bounds.1

end Direct300.S3908
