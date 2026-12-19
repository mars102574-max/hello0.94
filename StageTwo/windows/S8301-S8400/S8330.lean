import Direct300.Schedule

namespace Direct300.S8330

def slice : Slice := ⟨28686408793, 28689698134, 96981272882, 96992916833, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205584 := by decide +kernel

def plan : Schedule 28686408793 28689698134 96981272882 96992916833 :=
  .leaf slice bounds.1

end Direct300.S8330
