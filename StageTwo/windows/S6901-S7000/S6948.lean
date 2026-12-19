import Direct300.Schedule

namespace Direct300.S6948

def slice : Slice := ⟨24123269136, 24126584298, 80889334806, 80900978756, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207198 := by decide +kernel

def plan : Schedule 24123269136 24126584298 80889334806 80900978756 :=
  .leaf slice bounds.1

end Direct300.S6948
