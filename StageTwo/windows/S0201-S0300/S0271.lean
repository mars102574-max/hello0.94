import Direct300.Schedule

namespace Direct300.S0271

def slice : Slice := ⟨1099595669, 1103455289, 3146667411, 3158327680, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 241227 := by decide +kernel

def plan : Schedule 1099595669 1103455289 3146667411 3158327680 :=
  .leaf slice bounds.1

end Direct300.S0271
