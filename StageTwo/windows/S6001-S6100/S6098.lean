import Direct300.Schedule

namespace Direct300.S6098

def slice : Slice := ⟨21297562456, 21300896438, 70991977810, 71003621761, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208374 := by decide +kernel

def plan : Schedule 21297562456 21300896438 70991977810 71003621761 :=
  .leaf slice bounds.1

end Direct300.S6098
