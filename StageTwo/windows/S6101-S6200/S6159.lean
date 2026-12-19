import Direct300.Schedule

namespace Direct300.S6159

def slice : Slice := ⟨21500891970, 21504224509, 71702258725, 71713902674, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208284 := by decide +kernel

def plan : Schedule 21500891970 21504224509 71702258725 71713902674 :=
  .leaf slice bounds.1

end Direct300.S6159
