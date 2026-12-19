import Direct300.Schedule

namespace Direct300.S0113

def slice : Slice := ⟨478277841, 482309885, 1305297309, 1316945824, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 252003 := by decide +kernel

def plan : Schedule 478277841 482309885 1305297309 1316945824 :=
  .leaf slice bounds.1

end Direct300.S0113
