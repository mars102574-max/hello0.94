import Direct300.Schedule

namespace Direct300.S5657

def slice : Slice := ⟨19824895660, 19828240563, 65856996123, 65868640073, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209057 := by decide +kernel

def plan : Schedule 19824895660 19828240563 65856996123 65868640073 :=
  .leaf slice bounds.1

end Direct300.S5657
