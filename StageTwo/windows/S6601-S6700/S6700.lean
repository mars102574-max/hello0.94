import Direct300.Schedule

namespace Direct300.S6700

def slice : Slice := ⟨23300463266, 23303783648, 78001635355, 78013279301, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207524 := by decide +kernel

def plan : Schedule 23300463266 23303783648 78001635355 78013279301 :=
  .leaf slice bounds.1

end Direct300.S6700
