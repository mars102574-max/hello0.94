import Direct300.Schedule

namespace Direct300.S6842

def slice : Slice := ⟨23771744275, 23775061643, 79655076169, 79666720118, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207336 := by decide +kernel

def plan : Schedule 23771744275 23775061643 79655076169 79666720118 :=
  .leaf slice bounds.1

end Direct300.S6842
