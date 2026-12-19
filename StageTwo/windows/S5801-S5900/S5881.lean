import Direct300.Schedule

namespace Direct300.S5881

def slice : Slice := ⟨20573518536, 20576857780, 68465240791, 68476884739, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208703 := by decide +kernel

def plan : Schedule 20573518536 20576857780 68465240791 68476884739 :=
  .leaf slice bounds.1

end Direct300.S5881
