import Direct300.Schedule

namespace Direct300.S4312

def slice : Slice := ⟨15300326304, 15303711603, 50195821632, 50207466638, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 211582 := by decide +kernel

def plan : Schedule 15300326304 15303711603 50195821632 50207466638 :=
  .leaf slice bounds.1

end Direct300.S4312
