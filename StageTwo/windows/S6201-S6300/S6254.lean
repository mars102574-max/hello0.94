import Direct300.Schedule

namespace Direct300.S6254

def slice : Slice := ⟨21817378685, 21820709007, 72808433918, 72820077868, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208146 := by decide +kernel

def plan : Schedule 21817378685 21820709007 72808433918 72820077868 :=
  .leaf slice bounds.1

end Direct300.S6254
