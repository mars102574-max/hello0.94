import Direct300.Schedule

namespace Direct300.S9078

def slice : Slice := ⟨31142245216, 31145522454, 105690947039, 105702590988, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204828 := by decide +kernel

def plan : Schedule 31142245216 31145522454 105690947039 105702590988 :=
  .leaf slice bounds.1

end Direct300.S9078
