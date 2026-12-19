import Direct300.Schedule

namespace Direct300.S4296

def slice : Slice := ⟨15246156785, 15249542641, 50009501478, 50021146490, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211616 := by decide +kernel

def plan : Schedule 15246156785 15249542641 50009501478 50021146490 :=
  .leaf slice bounds.1

end Direct300.S4296
