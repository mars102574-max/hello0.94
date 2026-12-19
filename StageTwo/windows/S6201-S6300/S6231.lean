import Direct300.Schedule

namespace Direct300.S6231

def slice : Slice := ⟨21740774878, 21744105733, 72540623082, 72552267030, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208179 := by decide +kernel

def plan : Schedule 21740774878 21744105733 72540623082 72552267030 :=
  .leaf slice bounds.1

end Direct300.S6231
