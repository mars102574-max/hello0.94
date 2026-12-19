import Direct300.Schedule

namespace Direct300.S6508

def slice : Slice := ⟨22662547734, 22665872305, 75765997067, 75777641016, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207786 := by decide +kernel

def plan : Schedule 22662547734 22665872305 75765997067 75777641016 :=
  .leaf slice bounds.1

end Direct300.S6508
