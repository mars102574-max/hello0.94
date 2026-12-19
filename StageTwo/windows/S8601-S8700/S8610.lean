import Direct300.Schedule

namespace Direct300.S8610

def slice : Slice := ⟨29606769810, 29610054488, 100241578717, 100253222668, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205293 := by decide +kernel

def plan : Schedule 29606769810 29610054488 100241578717 100253222668 :=
  .leaf slice bounds.1

end Direct300.S8610
