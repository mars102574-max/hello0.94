import Direct300.Schedule

namespace Direct300.S0937

def slice : Slice := ⟨3573752504, 3577377881, 10897266039, 10908898011, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 226587 := by decide +kernel

def plan : Schedule 3573752504 3577377881 10897266039 10908898011 :=
  .leaf slice bounds.1

end Direct300.S0937
