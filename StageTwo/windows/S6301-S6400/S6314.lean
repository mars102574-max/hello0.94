import Direct300.Schedule

namespace Direct300.S6314

def slice : Slice := ⟨22017157204, 22020486145, 73507070881, 73518714830, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208059 := by decide +kernel

def plan : Schedule 22017157204 22020486145 73507070881 73518714830 :=
  .leaf slice bounds.1

end Direct300.S6314
