import Direct300.Schedule

namespace Direct300.S5640

def slice : Slice := ⟨19768028360, 19771373702, 65659048983, 65670692932, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209084 := by decide +kernel

def plan : Schedule 19768028360 19771373702 65659048983 65670692932 :=
  .leaf slice bounds.1

end Direct300.S5640
