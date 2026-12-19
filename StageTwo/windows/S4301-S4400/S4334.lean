import Direct300.Schedule

namespace Direct300.S4334

def slice : Slice := ⟨15374794912, 15378179452, 50452011838, 50463656848, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211534 := by decide +kernel

def plan : Schedule 15374794912 15378179452 50452011838 50463656848 :=
  .leaf slice bounds.1

end Direct300.S4334
