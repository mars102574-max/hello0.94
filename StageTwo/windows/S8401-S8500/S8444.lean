import Direct300.Schedule

namespace Direct300.S8444

def slice : Slice := ⟨29061284974, 29064572396, 98308683117, 98320327066, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205464 := by decide +kernel

def plan : Schedule 29061284974 29064572396 98308683117 98320327066 :=
  .leaf slice bounds.1

end Direct300.S8444
