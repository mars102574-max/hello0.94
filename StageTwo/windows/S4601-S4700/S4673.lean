import Direct300.Schedule

namespace Direct300.S4673

def slice : Slice := ⟨16520140524, 16523513546, 54399349909, 54410993857, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210814 := by decide +kernel

def plan : Schedule 16520140524 16523513546 54399349909 54410993857 :=
  .leaf slice bounds.1

end Direct300.S4673
