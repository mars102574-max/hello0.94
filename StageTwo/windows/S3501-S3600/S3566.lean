import Direct300.Schedule

namespace Direct300.S3566

def slice : Slice := ⟨12764570862, 12767984780, 41508644596, 41520289606, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213370 := by decide +kernel

def plan : Schedule 12764570862 12767984780 41508644596 41520289606 :=
  .leaf slice bounds.1

end Direct300.S3566
