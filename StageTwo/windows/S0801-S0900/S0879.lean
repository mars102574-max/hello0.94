import Direct300.Schedule

namespace Direct300.S0879

def slice : Slice := ⟨3363161358, 3366797683, 10222611803, 10234243772, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227271 := by decide +kernel

def plan : Schedule 3363161358 3366797683 10222611803 10234243772 :=
  .leaf slice bounds.1

end Direct300.S0879
