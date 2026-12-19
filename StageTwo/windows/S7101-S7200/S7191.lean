import Direct300.Schedule

namespace Direct300.S7191

def slice : Slice := ⟨24928253995, 24931564234, 83718814510, 83730458461, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206890 := by decide +kernel

def plan : Schedule 24928253995 24931564234 83718814510 83730458461 :=
  .leaf slice bounds.1

end Direct300.S7191
