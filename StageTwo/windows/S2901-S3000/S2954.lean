import Direct300.Schedule

namespace Direct300.S2954

def slice : Slice := ⟨10666715732, 10670158487, 34381898826, 34393543838, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215173 := by decide +kernel

def plan : Schedule 10666715732 10670158487 34381898826 34393543838 :=
  .leaf slice bounds.1

end Direct300.S2954
