import Direct300.Schedule

namespace Direct300.S7492

def slice : Slice := ⟨25923751116, 25927055501, 87223643281, 87235287233, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206525 := by decide +kernel

def plan : Schedule 25923751116 25927055501 87223643281 87235287233 :=
  .leaf slice bounds.1

end Direct300.S7492
