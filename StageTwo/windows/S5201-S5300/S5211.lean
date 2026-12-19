import Direct300.Schedule

namespace Direct300.S5211

def slice : Slice := ⟨18330420589, 18333777520, 60663794689, 60675438638, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209809 := by decide +kernel

def plan : Schedule 18330420589 18333777520 60663794689 60675438638 :=
  .leaf slice bounds.1

end Direct300.S5211
