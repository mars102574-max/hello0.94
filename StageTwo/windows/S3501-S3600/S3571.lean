import Direct300.Schedule

namespace Direct300.S3571

def slice : Slice := ⟨12781640025, 12785053730, 41566869644, 41578514655, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213357 := by decide +kernel

def plan : Schedule 12781640025 12785053730 41566869644 41578514655 :=
  .leaf slice bounds.1

end Direct300.S3571
