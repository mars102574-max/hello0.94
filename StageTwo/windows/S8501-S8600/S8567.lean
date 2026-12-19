import Direct300.Schedule

namespace Direct300.S8567

def slice : Slice := ⟨29465513171, 29468798554, 99740888891, 99752532842, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205337 := by decide +kernel

def plan : Schedule 29465513171 29468798554 99740888891 99752532842 :=
  .leaf slice bounds.1

end Direct300.S8567
