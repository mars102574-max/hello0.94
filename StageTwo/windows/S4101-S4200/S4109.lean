import Direct300.Schedule

namespace Direct300.S4109

def slice : Slice := ⟨14612380347, 14615772867, 47831884717, 47843529725, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212033 := by decide +kernel

def plan : Schedule 14612380347 14615772867 47831884717 47843529725 :=
  .leaf slice bounds.1

end Direct300.S4109
