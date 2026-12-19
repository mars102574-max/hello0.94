import Direct300.Schedule

namespace Direct300.S8080

def slice : Slice := ⟨27863535667, 27866829317, 94070285533, 94081929481, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205854 := by decide +kernel

def plan : Schedule 27863535667 27866829317 94070285533 94081929481 :=
  .leaf slice bounds.1

end Direct300.S8080
