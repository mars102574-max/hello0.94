import Direct300.Schedule

namespace Direct300.S7591

def slice : Slice := ⟨26250793324, 26254095838, 88376394275, 88388038222, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206408 := by decide +kernel

def plan : Schedule 26250793324 26254095838 88376394275 88388038222 :=
  .leaf slice bounds.1

end Direct300.S7591
