import Direct300.Schedule

namespace Direct300.S6356

def slice : Slice := ⟨22156953060, 22160281042, 73996116758, 74007760706, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207999 := by decide +kernel

def plan : Schedule 22156953060 22160281042 73996116758 74007760706 :=
  .leaf slice bounds.1

end Direct300.S6356
