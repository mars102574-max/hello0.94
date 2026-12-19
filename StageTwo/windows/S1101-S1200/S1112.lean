import Direct300.Schedule

namespace Direct300.S1112

def slice : Slice := ⟨4205588891, 4209185240, 12932860723, 12944492695, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 224772 := by decide +kernel

def plan : Schedule 4205588891 4209185240 12932860723 12944492695 :=
  .leaf slice bounds.1

end Direct300.S1112
