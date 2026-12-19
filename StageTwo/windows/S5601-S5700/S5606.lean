import Direct300.Schedule

namespace Direct300.S5606

def slice : Slice := ⟨19654271291, 19657617516, 65263154704, 65274798652, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209140 := by decide +kernel

def plan : Schedule 19654271291 19657617516 65263154704 65274798652 :=
  .leaf slice bounds.1

end Direct300.S5606
