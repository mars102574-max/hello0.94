import Direct300.Schedule

namespace Direct300.S5880

def slice : Slice := ⟨20570179266, 20573518536, 68453596839, 68465240791, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208705 := by decide +kernel

def plan : Schedule 20570179266 20573518536 68453596839 68465240791 :=
  .leaf slice bounds.1

end Direct300.S5880
