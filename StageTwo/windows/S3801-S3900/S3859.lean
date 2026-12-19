import Direct300.Schedule

namespace Direct300.S3859

def slice : Slice := ⟨13763078489, 13766480453, 44920632359, 44932277367, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212623 := by decide +kernel

def plan : Schedule 13763078489 13766480453 44920632359 44932277367 :=
  .leaf slice bounds.1

end Direct300.S3859
