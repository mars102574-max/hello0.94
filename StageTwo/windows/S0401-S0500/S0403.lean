import Direct300.Schedule

namespace Direct300.S0403

def slice : Slice := ⟨1603775763, 1607551067, 4685794265, 4697426235, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 235957 := by decide +kernel

def plan : Schedule 1603775763 1607551067 4685794265 4697426235 :=
  .leaf slice bounds.1

end Direct300.S0403
