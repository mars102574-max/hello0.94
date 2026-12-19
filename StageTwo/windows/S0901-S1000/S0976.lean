import Direct300.Schedule

namespace Direct300.S0976

def slice : Slice := ⟨3715009051, 3718627473, 11350912857, 11362544826, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226152 := by decide +kernel

def plan : Schedule 3715009051 3718627473 11350912857 11362544826 :=
  .leaf slice bounds.1

end Direct300.S0976
