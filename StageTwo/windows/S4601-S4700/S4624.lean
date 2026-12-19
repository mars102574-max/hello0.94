import Direct300.Schedule

namespace Direct300.S4624

def slice : Slice := ⟨16354823393, 16358197980, 53828796385, 53840440335, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210912 := by decide +kernel

def plan : Schedule 16354823393 16358197980 53828796385 53840440335 :=
  .leaf slice bounds.1

end Direct300.S4624
