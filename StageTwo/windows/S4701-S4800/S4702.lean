import Direct300.Schedule

namespace Direct300.S4702

def slice : Slice := ⟨16617945307, 16621317411, 54737024442, 54748668388, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210757 := by decide +kernel

def plan : Schedule 16617945307 16621317411 54737024442 54748668388 :=
  .leaf slice bounds.1

end Direct300.S4702
