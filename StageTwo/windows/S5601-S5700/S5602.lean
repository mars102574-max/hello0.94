import Direct300.Schedule

namespace Direct300.S5602

def slice : Slice := ⟨19640886130, 19644232459, 65216578907, 65228222855, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209146 := by decide +kernel

def plan : Schedule 19640886130 19644232459 65216578907 65228222855 :=
  .leaf slice bounds.1

end Direct300.S5602
