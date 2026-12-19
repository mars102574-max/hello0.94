import Direct300.Schedule

namespace Direct300.S7735

def slice : Slice := ⟨26726163629, 26729463471, 90053122987, 90064766937, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206241 := by decide +kernel

def plan : Schedule 26726163629 26729463471 90053122987 90064766937 :=
  .leaf slice bounds.1

end Direct300.S7735
