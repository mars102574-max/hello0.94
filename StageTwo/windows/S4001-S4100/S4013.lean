import Direct300.Schedule

namespace Direct300.S4013

def slice : Slice := ⟨14286526927, 14289922998, 46713963812, 46725608821, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212255 := by decide +kernel

def plan : Schedule 14286526927 14289922998 46713963812 46725608821 :=
  .leaf slice bounds.1

end Direct300.S4013
