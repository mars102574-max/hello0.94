import Direct300.Schedule

namespace Direct300.S0265

def slice : Slice := ⟨1076422861, 1080286807, 3076705815, 3088366079, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 241497 := by decide +kernel

def plan : Schedule 1076422861 1080286807 3076705815 3088366079 :=
  .leaf slice bounds.1

end Direct300.S0265
