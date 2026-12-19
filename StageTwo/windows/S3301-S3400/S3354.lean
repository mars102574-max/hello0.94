import Direct300.Schedule

namespace Direct300.S3354

def slice : Slice := ⟨12039837133, 12043260385, 39039902599, 39051547606, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213954 := by decide +kernel

def plan : Schedule 12039837133 12043260385 39039902599 39051547606 :=
  .leaf slice bounds.1

end Direct300.S3354
