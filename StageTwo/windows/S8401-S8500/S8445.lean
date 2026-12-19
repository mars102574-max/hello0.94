import Direct300.Schedule

namespace Direct300.S8445

def slice : Slice := ⟨29064572396, 29067859801, 98320327066, 98331971014, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205463 := by decide +kernel

def plan : Schedule 29064572396 29067859801 98320327066 98331971014 :=
  .leaf slice bounds.1

end Direct300.S8445
