import Direct300.Schedule

namespace Direct300.S8971

def slice : Slice := ⟨30791491065, 30794769967, 104445044454, 104456688403, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204932 := by decide +kernel

def plan : Schedule 30791491065 30794769967 104445044454 104456688403 :=
  .leaf slice bounds.1

end Direct300.S8971
