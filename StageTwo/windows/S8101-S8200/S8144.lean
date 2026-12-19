import Direct300.Schedule

namespace Direct300.S8144

def slice : Slice := ⟨28074294070, 28077586604, 94815498294, 94827142245, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205784 := by decide +kernel

def plan : Schedule 28074294070 28077586604 94815498294 94827142245 :=
  .leaf slice bounds.1

end Direct300.S8144
