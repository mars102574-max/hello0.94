import Direct300.Schedule

namespace Direct300.S6523

def slice : Slice := ⟨22712413973, 22715738212, 75940656309, 75952300258, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207765 := by decide +kernel

def plan : Schedule 22712413973 22715738212 75940656309 75952300258 :=
  .leaf slice bounds.1

end Direct300.S6523
