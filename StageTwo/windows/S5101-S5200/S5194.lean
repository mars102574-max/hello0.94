import Direct300.Schedule

namespace Direct300.S5194

def slice : Slice := ⟨18273348445, 18276705856, 60465847550, 60477491499, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209839 := by decide +kernel

def plan : Schedule 18273348445 18276705856 60465847550 60477491499 :=
  .leaf slice bounds.1

end Direct300.S5194
