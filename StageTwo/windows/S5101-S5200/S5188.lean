import Direct300.Schedule

namespace Direct300.S5188

def slice : Slice := ⟨18253203383, 18256560964, 60395983851, 60407627801, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209849 := by decide +kernel

def plan : Schedule 18253203383 18256560964 60395983851 60407627801 :=
  .leaf slice bounds.1

end Direct300.S5188
