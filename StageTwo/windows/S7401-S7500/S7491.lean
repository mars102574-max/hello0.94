import Direct300.Schedule

namespace Direct300.S7491

def slice : Slice := ⟨25920446713, 25923751116, 87211999332, 87223643281, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206526 := by decide +kernel

def plan : Schedule 25920446713 25923751116 87211999332 87223643281 :=
  .leaf slice bounds.1

end Direct300.S7491
