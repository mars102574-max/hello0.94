import Direct300.Schedule

namespace Direct300.S1890

def slice : Slice := ⟨6969190251, 6972703348, 21991608794, 22003253805, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219569 := by decide +kernel

def plan : Schedule 6969190251 6972703348 21991608794 22003253805 :=
  .leaf slice bounds.1

end Direct300.S1890
