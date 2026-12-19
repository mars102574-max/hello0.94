import Direct300.Schedule

namespace Direct300.S7509

def slice : Slice := ⟨25979923065, 25983227127, 87421590422, 87433234374, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206504 := by decide +kernel

def plan : Schedule 25979923065 25983227127 87421590422 87433234374 :=
  .leaf slice bounds.1

end Direct300.S7509
