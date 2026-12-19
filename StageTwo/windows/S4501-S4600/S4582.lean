import Direct300.Schedule

namespace Direct300.S4582

def slice : Slice := ⟨16213061652, 16216437594, 53339750511, 53351394459, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210997 := by decide +kernel

def plan : Schedule 16213061652 16216437594 53339750511 53351394459 :=
  .leaf slice bounds.1

end Direct300.S4582
