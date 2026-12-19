import Direct300.Schedule

namespace Direct300.S0999

def slice : Slice := ⟨3798189003, 3801803465, 11618448157, 11630080128, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225904 := by decide +kernel

def plan : Schedule 3798189003 3801803465 11618448157 11630080128 :=
  .leaf slice bounds.1

end Direct300.S0999
