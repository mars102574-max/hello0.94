import Direct300.Schedule

namespace Direct300.S9231

def slice : Slice := ⟨31643484143, 31646759039, 107472471300, 107484115248, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204681 := by decide +kernel

def plan : Schedule 31643484143 31646759039 107472471300 107484115248 :=
  .leaf slice bounds.1

end Direct300.S9231
