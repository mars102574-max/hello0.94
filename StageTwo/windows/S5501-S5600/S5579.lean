import Direct300.Schedule

namespace Direct300.S5579

def slice : Slice := ⟨19563913346, 19567260276, 64948768069, 64960412017, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209184 := by decide +kernel

def plan : Schedule 19563913346 19567260276 64948768069 64960412017 :=
  .leaf slice bounds.1

end Direct300.S5579
