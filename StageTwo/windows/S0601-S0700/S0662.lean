import Direct300.Schedule

namespace Direct300.S0662

def slice : Slice := ⟨2568973927, 2572659618, 7698474395, 7710106365, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230356 := by decide +kernel

def plan : Schedule 2568973927 2572659618 7698474395 7710106365 :=
  .leaf slice bounds.1

end Direct300.S0662
