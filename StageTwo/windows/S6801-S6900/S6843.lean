import Direct300.Schedule

namespace Direct300.S6843

def slice : Slice := ⟨23775061643, 23778378990, 79666720118, 79678364066, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207335 := by decide +kernel

def plan : Schedule 23775061643 23778378990 79666720118 79678364066 :=
  .leaf slice bounds.1

end Direct300.S6843
