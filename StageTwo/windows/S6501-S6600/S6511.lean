import Direct300.Schedule

namespace Direct300.S6511

def slice : Slice := ⟨22672521380, 22675845885, 75800928914, 75812572866, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207782 := by decide +kernel

def plan : Schedule 22672521380 22675845885 75800928914 75812572866 :=
  .leaf slice bounds.1

end Direct300.S6511
