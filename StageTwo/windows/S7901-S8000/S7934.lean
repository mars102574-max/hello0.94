import Direct300.Schedule

namespace Direct300.S7934

def slice : Slice := ⟨27382473365, 27385769600, 92370268920, 92381912870, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206015 := by decide +kernel

def plan : Schedule 27382473365 27385769600 92370268920 92381912870 :=
  .leaf slice bounds.1

end Direct300.S7934
