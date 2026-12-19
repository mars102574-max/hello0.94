import Direct300.Schedule

namespace Direct300.S4283

def slice : Slice := ⟨15202137494, 15205523803, 49858116355, 49869761367, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211645 := by decide +kernel

def plan : Schedule 15202137494 15205523803 49858116355 49869761367 :=
  .leaf slice bounds.1

end Direct300.S4283
