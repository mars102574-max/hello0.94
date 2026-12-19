import Direct300.Schedule

namespace Direct300.S7443

def slice : Slice := ⟨25761812925, 25765118245, 86653089760, 86664733710, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206583 := by decide +kernel

def plan : Schedule 25761812925 25765118245 86653089760 86664733710 :=
  .leaf slice bounds.1

end Direct300.S7443
