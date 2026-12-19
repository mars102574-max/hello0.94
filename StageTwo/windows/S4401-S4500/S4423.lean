import Direct300.Schedule

namespace Direct300.S4423

def slice : Slice := ⟨15675868980, 15679250179, 51488362556, 51500006506, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211325 := by decide +kernel

def plan : Schedule 15675868980 15679250179 51488362556 51500006506 :=
  .leaf slice bounds.1

end Direct300.S4423
