import Direct300.Schedule

namespace Direct300.S5647

def slice : Slice := ⟨19791445212, 19794790373, 65740556630, 65752200580, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209073 := by decide +kernel

def plan : Schedule 19791445212 19794790373 65740556630 65752200580 :=
  .leaf slice bounds.1

end Direct300.S5647
