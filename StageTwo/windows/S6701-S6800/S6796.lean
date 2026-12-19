import Direct300.Schedule

namespace Direct300.S6796

def slice : Slice := ⟨23619122594, 23622440931, 79119454495, 79131098444, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207397 := by decide +kernel

def plan : Schedule 23619122594 23622440931 79119454495 79131098444 :=
  .leaf slice bounds.1

end Direct300.S6796
