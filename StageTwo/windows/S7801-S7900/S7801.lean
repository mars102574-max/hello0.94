import Direct300.Schedule

namespace Direct300.S7801

def slice : Slice := ⟨26943913866, 26947212500, 90821623650, 90833267599, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206165 := by decide +kernel

def plan : Schedule 26943913866 26947212500 90821623650 90833267599 :=
  .leaf slice bounds.1

end Direct300.S7801
