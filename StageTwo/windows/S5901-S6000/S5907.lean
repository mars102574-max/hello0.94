import Direct300.Schedule

namespace Direct300.S5907

def slice : Slice := ⟨20660330865, 20663669468, 68767983474, 68779627424, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208663 := by decide +kernel

def plan : Schedule 20660330865 20663669468 68767983474 68779627424 :=
  .leaf slice bounds.1

end Direct300.S5907
