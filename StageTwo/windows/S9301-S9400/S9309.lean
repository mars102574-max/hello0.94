import Direct300.Schedule

namespace Direct300.S9309

def slice : Slice := ⟨31898880626, 31902154344, 108380699353, 108392343301, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204608 := by decide +kernel

def plan : Schedule 31898880626 31902154344 108380699353 108392343301 :=
  .leaf slice bounds.1

end Direct300.S9309
