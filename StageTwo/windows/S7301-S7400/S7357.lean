import Direct300.Schedule

namespace Direct300.S7357

def slice : Slice := ⟨25477483452, 25480790430, 85651710111, 85663354061, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206687 := by decide +kernel

def plan : Schedule 25477483452 25480790430 85651710111 85663354061 :=
  .leaf slice bounds.1

end Direct300.S7357
