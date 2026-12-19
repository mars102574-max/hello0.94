import Direct300.Schedule

namespace Direct300.S9206

def slice : Slice := ⟨31561606803, 31564882079, 107181372565, 107193016515, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204705 := by decide +kernel

def plan : Schedule 31561606803 31564882079 107181372565 107193016515 :=
  .leaf slice bounds.1

end Direct300.S9206
