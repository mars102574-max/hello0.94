import Direct300.Schedule

namespace Direct300.S0264

def slice : Slice := ⟨1072558182, 1076422861, 3065045546, 3076705815, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 241543 := by decide +kernel

def plan : Schedule 1072558182 1076422861 3065045546 3076705815 :=
  .leaf slice bounds.1

end Direct300.S0264
