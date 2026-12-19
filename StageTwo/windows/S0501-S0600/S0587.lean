import Direct300.Schedule

namespace Direct300.S0587

def slice : Slice := ⟨2291754091, 2295461111, 6826076675, 6837708642, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 231689 := by decide +kernel

def plan : Schedule 2291754091 2295461111 6826076675 6837708642 :=
  .leaf slice bounds.1

end Direct300.S0587
