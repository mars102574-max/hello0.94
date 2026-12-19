import Direct300.Schedule

namespace Direct300.S5434

def slice : Slice := ⟨19078328536, 19081679319, 63260395405, 63272039355, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209424 := by decide +kernel

def plan : Schedule 19078328536 19081679319 63260395405 63272039355 :=
  .leaf slice bounds.1

end Direct300.S5434
