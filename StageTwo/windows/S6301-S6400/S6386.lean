import Direct300.Schedule

namespace Direct300.S6386

def slice : Slice := ⟨22256782668, 22260109970, 74345435240, 74357079188, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207957 := by decide +kernel

def plan : Schedule 22256782668 22260109970 74345435240 74357079188 :=
  .leaf slice bounds.1

end Direct300.S6386
