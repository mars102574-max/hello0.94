import Direct300.Schedule

namespace Direct300.S7116

def slice : Slice := ⟨24679929220, 24683240958, 82845518306, 82857162255, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206984 := by decide +kernel

def plan : Schedule 24679929220 24683240958 82845518306 82857162255 :=
  .leaf slice bounds.1

end Direct300.S7116
