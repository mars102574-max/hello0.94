import Direct300.Schedule

namespace Direct300.S0985

def slice : Slice := ⟨3747568592, 3751185452, 11455600583, 11467232552, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226054 := by decide +kernel

def plan : Schedule 3747568592 3751185452 11455600583 11467232552 :=
  .leaf slice bounds.1

end Direct300.S0985
