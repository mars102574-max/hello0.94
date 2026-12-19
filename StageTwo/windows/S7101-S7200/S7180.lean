import Direct300.Schedule

namespace Direct300.S7180

def slice : Slice := ⟨24891840060, 24895150517, 83590731068, 83602375017, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206904 := by decide +kernel

def plan : Schedule 24891840060 24895150517 83590731068 83602375017 :=
  .leaf slice bounds.1

end Direct300.S7180
