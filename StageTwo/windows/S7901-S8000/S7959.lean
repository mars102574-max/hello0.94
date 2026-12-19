import Direct300.Schedule

namespace Direct300.S7959

def slice : Slice := ⟨27464873878, 27468169666, 92661367655, 92673011602, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205987 := by decide +kernel

def plan : Schedule 27464873878 27468169666 92661367655 92673011602 :=
  .leaf slice bounds.1

end Direct300.S7959
