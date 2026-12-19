import Direct300.Schedule

namespace Direct300.S8600

def slice : Slice := ⟨29573922135, 29577206976, 100125139225, 100136783174, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205303 := by decide +kernel

def plan : Schedule 29573922135 29577206976 100125139225 100136783174 :=
  .leaf slice bounds.1

end Direct300.S8600
