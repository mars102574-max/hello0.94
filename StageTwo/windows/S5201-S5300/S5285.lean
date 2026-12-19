import Direct300.Schedule

namespace Direct300.S5285

def slice : Slice := ⟨18578757670, 18582112530, 61525446943, 61537090894, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209679 := by decide +kernel

def plan : Schedule 18578757670 18582112530 61525446943 61537090894 :=
  .leaf slice bounds.1

end Direct300.S5285
