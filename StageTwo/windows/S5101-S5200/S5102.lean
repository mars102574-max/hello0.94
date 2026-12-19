import Direct300.Schedule

namespace Direct300.S5102

def slice : Slice := ⟨17964344740, 17967704781, 59394604202, 59406248153, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210003 := by decide +kernel

def plan : Schedule 17964344740 17967704781 59394604202 59406248153 :=
  .leaf slice bounds.1

end Direct300.S5102
