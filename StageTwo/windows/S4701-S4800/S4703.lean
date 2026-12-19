import Direct300.Schedule

namespace Direct300.S4703

def slice : Slice := ⟨16621317411, 16624689484, 54748668388, 54760312338, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210755 := by decide +kernel

def plan : Schedule 16621317411 16624689484 54748668388 54760312338 :=
  .leaf slice bounds.1

end Direct300.S4703
