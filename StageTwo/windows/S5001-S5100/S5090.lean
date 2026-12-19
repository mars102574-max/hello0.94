import Direct300.Schedule

namespace Direct300.S5090

def slice : Slice := ⟨17924021999, 17927382387, 59254876809, 59266520759, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210025 := by decide +kernel

def plan : Schedule 17924021999 17927382387 59254876809 59266520759 :=
  .leaf slice bounds.1

end Direct300.S5090
