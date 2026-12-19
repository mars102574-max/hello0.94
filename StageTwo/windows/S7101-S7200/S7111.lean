import Direct300.Schedule

namespace Direct300.S7111

def slice : Slice := ⟨24663370226, 24666682065, 82787298560, 82798942509, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206990 := by decide +kernel

def plan : Schedule 24663370226 24666682065 82787298560 82798942509 :=
  .leaf slice bounds.1

end Direct300.S7111
