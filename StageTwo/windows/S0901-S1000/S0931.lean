import Direct300.Schedule

namespace Direct300.S0931

def slice : Slice := ⟨3551996407, 3555622881, 10827474224, 10839106193, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226655 := by decide +kernel

def plan : Schedule 3551996407 3555622881 10827474224 10839106193 :=
  .leaf slice bounds.1

end Direct300.S0931
