import Direct300.Schedule

namespace Direct300.S4079

def slice : Slice := ⟨14510587715, 14513981335, 47482534433, 47494179442, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212102 := by decide +kernel

def plan : Schedule 14510587715 14513981335 47482534433 47494179442 :=
  .leaf slice bounds.1

end Direct300.S4079
