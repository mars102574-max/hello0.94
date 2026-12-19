import Direct300.Schedule

namespace Direct300.S8869

def slice : Slice := ⟨30456960525, 30460241033, 103257361615, 103269005564, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205032 := by decide +kernel

def plan : Schedule 30456960525 30460241033 103257361615 103269005564 :=
  .leaf slice bounds.1

end Direct300.S8869
