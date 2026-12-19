import Direct300.Schedule

namespace Direct300.S7960

def slice : Slice := ⟨27468169666, 27471465437, 92673011602, 92684655553, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205986 := by decide +kernel

def plan : Schedule 27468169666 27471465437 92673011602 92684655553 :=
  .leaf slice bounds.1

end Direct300.S7960
