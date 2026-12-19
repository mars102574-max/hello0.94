import Direct300.Schedule

namespace Direct300.S3762

def slice : Slice := ⟨13432900426, 13436306235, 43791066446, 43802711456, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212864 := by decide +kernel

def plan : Schedule 13432900426 13436306235 43791066446 43802711456 :=
  .leaf slice bounds.1

end Direct300.S3762
