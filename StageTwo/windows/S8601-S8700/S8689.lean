import Direct300.Schedule

namespace Direct300.S8689

def slice : Slice := ⟨29866209095, 29869492487, 101161450720, 101173094671, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205212 := by decide +kernel

def plan : Schedule 29866209095 29869492487 101161450720 101173094671 :=
  .leaf slice bounds.1

end Direct300.S8689
