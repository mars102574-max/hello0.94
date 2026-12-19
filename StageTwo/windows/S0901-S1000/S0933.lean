import Direct300.Schedule

namespace Direct300.S0933

def slice : Slice := ⟨3559249172, 3562875279, 10850738162, 10862370131, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226632 := by decide +kernel

def plan : Schedule 3559249172 3562875279 10850738162 10862370131 :=
  .leaf slice bounds.1

end Direct300.S0933
