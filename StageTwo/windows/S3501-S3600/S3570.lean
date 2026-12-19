import Direct300.Schedule

namespace Direct300.S3570

def slice : Slice := ⟨12778226278, 12781640025, 41555224636, 41566869644, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213360 := by decide +kernel

def plan : Schedule 12778226278 12781640025 41555224636 41566869644 :=
  .leaf slice bounds.1

end Direct300.S3570
