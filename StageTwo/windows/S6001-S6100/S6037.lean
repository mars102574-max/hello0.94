import Direct300.Schedule

namespace Direct300.S6037

def slice : Slice := ⟨21094144440, 21097479880, 70281696896, 70293340845, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208465 := by decide +kernel

def plan : Schedule 21094144440 21097479880 70281696896 70293340845 :=
  .leaf slice bounds.1

end Direct300.S6037
