import Direct300.Schedule

namespace Direct300.S3463

def slice : Slice := ⟨12412706759, 12416125135, 40309208625, 40320853636, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213649 := by decide +kernel

def plan : Schedule 12412706759 12416125135 40309208625 40320853636 :=
  .leaf slice bounds.1

end Direct300.S3463
