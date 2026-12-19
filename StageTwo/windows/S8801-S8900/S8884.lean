import Direct300.Schedule

namespace Direct300.S8884

def slice : Slice := ⟨30506166481, 30509446752, 103432020854, 103443664804, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205017 := by decide +kernel

def plan : Schedule 30506166481 30509446752 103432020854 103443664804 :=
  .leaf slice bounds.1

end Direct300.S8884
