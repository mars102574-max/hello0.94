import Direct300.Schedule

namespace Direct300.S3433

def slice : Slice := ⟨12310134983, 12313554684, 39959858344, 39971503354, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213732 := by decide +kernel

def plan : Schedule 12310134983 12313554684 39959858344 39971503354 :=
  .leaf slice bounds.1

end Direct300.S3433
