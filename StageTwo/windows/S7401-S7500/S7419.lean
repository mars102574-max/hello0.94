import Direct300.Schedule

namespace Direct300.S7419

def slice : Slice := ⟨25682479497, 25685785277, 86373634976, 86385278923, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206612 := by decide +kernel

def plan : Schedule 25682479497 25685785277 86373634976 86385278923 :=
  .leaf slice bounds.1

end Direct300.S7419
