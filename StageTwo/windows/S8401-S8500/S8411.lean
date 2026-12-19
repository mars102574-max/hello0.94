import Direct300.Schedule

namespace Direct300.S8411

def slice : Slice := ⟨28952790659, 28956078634, 97924432786, 97936076737, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205499 := by decide +kernel

def plan : Schedule 28952790659 28956078634 97924432786 97936076737 :=
  .leaf slice bounds.1

end Direct300.S8411
