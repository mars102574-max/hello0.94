import Direct300.Schedule

namespace Direct300.S5394

def slice : Slice := ⟨18944275063, 18947626928, 62794637431, 62806281379, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209492 := by decide +kernel

def plan : Schedule 18944275063 18947626928 62794637431 62806281379 :=
  .leaf slice bounds.1

end Direct300.S5394
