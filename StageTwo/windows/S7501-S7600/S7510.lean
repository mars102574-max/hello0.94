import Direct300.Schedule

namespace Direct300.S7510

def slice : Slice := ⟨25983227127, 25986531169, 87433234374, 87444878321, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206503 := by decide +kernel

def plan : Schedule 25983227127 25986531169 87433234374 87444878321 :=
  .leaf slice bounds.1

end Direct300.S7510
