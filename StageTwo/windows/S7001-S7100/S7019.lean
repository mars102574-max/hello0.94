import Direct300.Schedule

namespace Direct300.S7019

def slice : Slice := ⟨24358594508, 24361908212, 81716055215, 81727699164, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207107 := by decide +kernel

def plan : Schedule 24358594508 24361908212 81716055215 81727699164 :=
  .leaf slice bounds.1

end Direct300.S7019
