import Direct300.Schedule

namespace Direct300.S8673

def slice : Slice := ⟨29813672627, 29816956278, 100975147530, 100986791481, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205229 := by decide +kernel

def plan : Schedule 29813672627 29816956278 100975147530 100986791481 :=
  .leaf slice bounds.1

end Direct300.S8673
