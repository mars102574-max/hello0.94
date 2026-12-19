import Direct300.Schedule

namespace Direct300.S6826

def slice : Slice := ⟨23718663527, 23721981232, 79468772976, 79480416928, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207357 := by decide +kernel

def plan : Schedule 23718663527 23721981232 79468772976 79480416928 :=
  .leaf slice bounds.1

end Direct300.S6826
