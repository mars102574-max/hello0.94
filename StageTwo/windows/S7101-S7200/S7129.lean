import Direct300.Schedule

namespace Direct300.S7129

def slice : Slice := ⟨24722980252, 24726291729, 82996889649, 83008533598, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206968 := by decide +kernel

def plan : Schedule 24722980252 24726291729 82996889649 83008533598 :=
  .leaf slice bounds.1

end Direct300.S7129
