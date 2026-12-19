import Direct300.Schedule

namespace Direct300.S5202

def slice : Slice := ⟨18300206942, 18303564126, 60558999145, 60570643091, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209824 := by decide +kernel

def plan : Schedule 18300206942 18303564126 60558999145 60570643091 :=
  .leaf slice bounds.1

end Direct300.S5202
