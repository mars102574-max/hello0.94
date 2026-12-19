import Direct300.Schedule

namespace Direct300.S0938

def slice : Slice := ⟨3577377881, 3581003075, 10908898011, 10920529980, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226575 := by decide +kernel

def plan : Schedule 3577377881 3581003075 10908898011 10920529980 :=
  .leaf slice bounds.1

end Direct300.S0938
