import Direct300.Schedule

namespace Direct300.S0957

def slice : Slice := ⟨3646225649, 3649847420, 11129905433, 11141537402, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226361 := by decide +kernel

def plan : Schedule 3646225649 3649847420 11129905433 11141537402 :=
  .leaf slice bounds.1

end Direct300.S0957
