import Direct300.Schedule

namespace Direct300.S5147

def slice : Slice := ⟨18115518086, 18118876834, 59918581925, 59930225875, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209922 := by decide +kernel

def plan : Schedule 18115518086 18118876834 59918581925 59930225875 :=
  .leaf slice bounds.1

end Direct300.S5147
