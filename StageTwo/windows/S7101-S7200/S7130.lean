import Direct300.Schedule

namespace Direct300.S7130

def slice : Slice := ⟨24726291729, 24729603186, 83008533598, 83020177546, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206967 := by decide +kernel

def plan : Schedule 24726291729 24729603186 83008533598 83020177546 :=
  .leaf slice bounds.1

end Direct300.S7130
