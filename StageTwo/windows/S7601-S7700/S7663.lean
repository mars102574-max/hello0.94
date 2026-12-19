import Direct300.Schedule

namespace Direct300.S7663

def slice : Slice := ⟨26488526595, 26491827766, 89214758630, 89226402580, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206324 := by decide +kernel

def plan : Schedule 26488526595 26491827766 89214758630 89226402580 :=
  .leaf slice bounds.1

end Direct300.S7663
