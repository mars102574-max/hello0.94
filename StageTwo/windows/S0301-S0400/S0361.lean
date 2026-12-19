import Direct300.Schedule

namespace Direct300.S0361

def slice : Slice := ⟨1444403475, 1448208508, 4196091376, 4207751645, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 237815 := by decide +kernel

def plan : Schedule 1444403475 1448208508 4196091376 4207751645 :=
  .leaf slice bounds.1

end Direct300.S0361
