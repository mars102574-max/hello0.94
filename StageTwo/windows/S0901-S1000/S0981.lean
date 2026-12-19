import Direct300.Schedule

namespace Direct300.S0981

def slice : Slice := ⟨3733099420, 3736716973, 11409072702, 11420704673, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226098 := by decide +kernel

def plan : Schedule 3733099420 3736716973 11409072702 11420704673 :=
  .leaf slice bounds.1

end Direct300.S0981
