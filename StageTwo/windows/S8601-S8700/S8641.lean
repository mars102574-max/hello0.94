import Direct300.Schedule

namespace Direct300.S8641

def slice : Slice := ⟨29708587216, 29711871387, 100602541149, 100614185098, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205261 := by decide +kernel

def plan : Schedule 29708587216 29711871387 100602541149 100614185098 :=
  .leaf slice bounds.1

end Direct300.S8641
