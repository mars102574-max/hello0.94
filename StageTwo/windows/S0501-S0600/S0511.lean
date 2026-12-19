import Direct300.Schedule

namespace Direct300.S0511

def slice : Slice := ⟨2009085959, 2012817875, 5942046982, 5953678953, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 233245 := by decide +kernel

def plan : Schedule 2009085959 2012817875 5942046982 5953678953 :=
  .leaf slice bounds.1

end Direct300.S0511
