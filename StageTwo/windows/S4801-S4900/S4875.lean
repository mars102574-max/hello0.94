import Direct300.Schedule

namespace Direct300.S4875

def slice : Slice := ⟨17200856331, 17204223086, 56751427688, 56763071637, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210423 := by decide +kernel

def plan : Schedule 17200856331 17204223086 56751427688 56763071637 :=
  .leaf slice bounds.1

end Direct300.S4875
