import Direct300.Schedule

namespace Direct300.S3353

def slice : Slice := ⟨12036413835, 12039837133, 39028257589, 39039902599, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213957 := by decide +kernel

def plan : Schedule 12036413835 12039837133 39028257589 39039902599 :=
  .leaf slice bounds.1

end Direct300.S3353
