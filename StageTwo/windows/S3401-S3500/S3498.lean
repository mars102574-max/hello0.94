import Direct300.Schedule

namespace Direct300.S3498

def slice : Slice := ⟨12532323827, 12535740672, 40716783955, 40728428966, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213553 := by decide +kernel

def plan : Schedule 12532323827 12535740672 40716783955 40728428966 :=
  .leaf slice bounds.1

end Direct300.S3498
