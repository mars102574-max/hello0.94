import Direct300.Schedule

namespace Direct300.S7607

def slice : Slice := ⟨26303631307, 26306933522, 88562697465, 88574341416, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206389 := by decide +kernel

def plan : Schedule 26303631307 26306933522 88562697465 88574341416 :=
  .leaf slice bounds.1

end Direct300.S7607
