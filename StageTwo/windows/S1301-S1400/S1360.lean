import Direct300.Schedule

namespace Direct300.S1360

def slice : Slice := ⟨5093849824, 5097416587, 15819753796, 15831398808, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 222923 := by decide +kernel

def plan : Schedule 5093849824 5097416587 15819753796 15831398808 :=
  .leaf slice bounds.1

end Direct300.S1360
