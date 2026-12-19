import Direct300.Schedule

namespace Direct300.S6432

def slice : Slice := ⟨22409815225, 22413141491, 74881056911, 74892700860, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207892 := by decide +kernel

def plan : Schedule 22409815225 22413141491 74881056911 74892700860 :=
  .leaf slice bounds.1

end Direct300.S6432
