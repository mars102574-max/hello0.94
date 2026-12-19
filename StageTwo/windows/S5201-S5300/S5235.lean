import Direct300.Schedule

namespace Direct300.S5235

def slice : Slice := ⟨18410979156, 18414335411, 60943249474, 60954893421, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209766 := by decide +kernel

def plan : Schedule 18410979156 18414335411 60943249474 60954893421 :=
  .leaf slice bounds.1

end Direct300.S5235
