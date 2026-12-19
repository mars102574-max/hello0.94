import Direct300.Schedule

namespace Direct300.S8114

def slice : Slice := ⟨27975509969, 27978803025, 94466179814, 94477823763, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205816 := by decide +kernel

def plan : Schedule 27975509969 27978803025 94466179814 94477823763 :=
  .leaf slice bounds.1

end Direct300.S8114
