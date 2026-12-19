import Direct300.Schedule

namespace Direct300.S8473

def slice : Slice := ⟨29156613438, 29159900376, 98646357650, 98658001598, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205434 := by decide +kernel

def plan : Schedule 29156613438 29159900376 98646357650 98658001598 :=
  .leaf slice bounds.1

end Direct300.S8473
