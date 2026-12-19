import Direct300.Schedule

namespace Direct300.S7866

def slice : Slice := ⟨27158287330, 27161584786, 91578480359, 91590124309, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206091 := by decide +kernel

def plan : Schedule 27158287330 27161584786 91578480359 91590124309 :=
  .leaf slice bounds.1

end Direct300.S7866
