import Direct300.Schedule

namespace Direct300.S0956

def slice : Slice := ⟨3642603699, 3646225649, 11118273463, 11129905433, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226372 := by decide +kernel

def plan : Schedule 3642603699 3646225649 11118273463 11129905433 :=
  .leaf slice bounds.1

end Direct300.S0956
