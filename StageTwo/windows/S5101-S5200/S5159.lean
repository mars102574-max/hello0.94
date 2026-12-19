import Direct300.Schedule

namespace Direct300.S5159

def slice : Slice := ⟨18155821178, 18159179583, 60058309319, 60069953268, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209901 := by decide +kernel

def plan : Schedule 18155821178 18159179583 60058309319 60069953268 :=
  .leaf slice bounds.1

end Direct300.S5159
