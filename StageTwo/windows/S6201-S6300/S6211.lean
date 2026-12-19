import Direct300.Schedule

namespace Direct300.S6211

def slice : Slice := ⟨21674152883, 21677484204, 72307744092, 72319388042, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208208 := by decide +kernel

def plan : Schedule 21674152883 21677484204 72307744092 72319388042 :=
  .leaf slice bounds.1

end Direct300.S6211
