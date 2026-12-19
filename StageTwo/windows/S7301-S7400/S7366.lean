import Direct300.Schedule

namespace Direct300.S7366

def slice : Slice := ⟨25507245554, 25510552357, 85756505656, 85768149605, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206676 := by decide +kernel

def plan : Schedule 25507245554 25510552357 85756505656 85768149605 :=
  .leaf slice bounds.1

end Direct300.S7366
