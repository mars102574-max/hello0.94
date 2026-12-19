import Direct300.Schedule

namespace Direct300.S7020

def slice : Slice := ⟨24361908212, 24365221895, 81727699164, 81739343110, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207106 := by decide +kernel

def plan : Schedule 24361908212 24365221895 81727699164 81739343110 :=
  .leaf slice bounds.1

end Direct300.S7020
