import Direct300.Schedule

namespace Direct300.S0975

def slice : Slice := ⟨3711390454, 3715009051, 11339280886, 11350912857, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226163 := by decide +kernel

def plan : Schedule 3711390454 3715009051 11339280886 11350912857 :=
  .leaf slice bounds.1

end Direct300.S0975
