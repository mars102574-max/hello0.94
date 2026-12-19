import Direct300.Schedule

namespace Direct300.S7557

def slice : Slice := ⟨26138496654, 26141799808, 87980499992, 87992143943, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206448 := by decide +kernel

def plan : Schedule 26138496654 26141799808 87980499992 87992143943 :=
  .leaf slice bounds.1

end Direct300.S7557
