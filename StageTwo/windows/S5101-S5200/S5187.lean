import Direct300.Schedule

namespace Direct300.S5187

def slice : Slice := ⟨18249845774, 18253203383, 60384339904, 60395983851, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209851 := by decide +kernel

def plan : Schedule 18249845774 18253203383 60384339904 60395983851 :=
  .leaf slice bounds.1

end Direct300.S5187
