import Direct300.Schedule

namespace Direct300.S3567

def slice : Slice := ⟨12767984780, 12771398655, 41520289606, 41531934615, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213368 := by decide +kernel

def plan : Schedule 12767984780 12771398655 41520289606 41531934615 :=
  .leaf slice bounds.1

end Direct300.S3567
