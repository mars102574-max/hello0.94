import Direct300.Schedule

namespace Direct300.S6844

def slice : Slice := ⟨23778378990, 23781696316, 79678364066, 79690008016, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207333 := by decide +kernel

def plan : Schedule 23778378990 23781696316 79678364066 79690008016 :=
  .leaf slice bounds.1

end Direct300.S6844
