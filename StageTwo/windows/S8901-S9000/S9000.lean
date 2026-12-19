import Direct300.Schedule

namespace Direct300.S9000

def slice : Slice := ⟨30886572876, 30889851325, 104782718985, 104794362934, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204904 := by decide +kernel

def plan : Schedule 30886572876 30889851325 104782718985 104794362934 :=
  .leaf slice bounds.1

end Direct300.S9000
