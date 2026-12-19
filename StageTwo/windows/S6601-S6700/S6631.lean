import Direct300.Schedule

namespace Direct300.S6631

def slice : Slice := ⟨23071304804, 23074626676, 77198202845, 77209846791, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207617 := by decide +kernel

def plan : Schedule 23071304804 23074626676 77198202845 77209846791 :=
  .leaf slice bounds.1

end Direct300.S6631
