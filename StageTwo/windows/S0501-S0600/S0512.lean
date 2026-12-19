import Direct300.Schedule

namespace Direct300.S0512

def slice : Slice := ⟨2012817875, 2016549437, 5953678953, 5965310922, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 233223 := by decide +kernel

def plan : Schedule 2012817875 2016549437 5953678953 5965310922 :=
  .leaf slice bounds.1

end Direct300.S0512
