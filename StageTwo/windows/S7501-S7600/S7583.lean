import Direct300.Schedule

namespace Direct300.S7583

def slice : Slice := ⟨26224372532, 26227675197, 88283242677, 88294886628, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206417 := by decide +kernel

def plan : Schedule 26224372532 26227675197 88283242677 88294886628 :=
  .leaf slice bounds.1

end Direct300.S7583
