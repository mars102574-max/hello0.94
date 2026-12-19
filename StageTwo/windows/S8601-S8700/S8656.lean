import Direct300.Schedule

namespace Direct300.S8656

def slice : Slice := ⟨29757848076, 29761132003, 100777200390, 100788844339, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205246 := by decide +kernel

def plan : Schedule 29757848076 29761132003 100777200390 100788844339 :=
  .leaf slice bounds.1

end Direct300.S8656
