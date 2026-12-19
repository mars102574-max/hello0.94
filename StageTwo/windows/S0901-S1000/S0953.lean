import Direct300.Schedule

namespace Direct300.S0953

def slice : Slice := ⟨3631736778, 3635359264, 11083377556, 11095009525, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226406 := by decide +kernel

def plan : Schedule 3631736778 3635359264 11083377556 11095009525 :=
  .leaf slice bounds.1

end Direct300.S0953
