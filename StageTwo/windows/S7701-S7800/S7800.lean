import Direct300.Schedule

namespace Direct300.S7800

def slice : Slice := ⟨26940615213, 26943913866, 90809979699, 90821623650, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206166 := by decide +kernel

def plan : Schedule 26940615213 26943913866 90809979699 90821623650 :=
  .leaf slice bounds.1

end Direct300.S7800
