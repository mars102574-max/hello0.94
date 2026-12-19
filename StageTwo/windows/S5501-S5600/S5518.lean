import Direct300.Schedule

namespace Direct300.S5518

def slice : Slice := ⟨19359700860, 19363049398, 64238487154, 64250131105, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209284 := by decide +kernel

def plan : Schedule 19359700860 19363049398 64238487154 64250131105 :=
  .leaf slice bounds.1

end Direct300.S5518
