import Direct300.Schedule

namespace Direct300.S4689

def slice : Slice := ⟨16574105074, 16577477589, 54585653098, 54597297047, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210783 := by decide +kernel

def plan : Schedule 16574105074 16577477589 54585653098 54597297047 :=
  .leaf slice bounds.1

end Direct300.S4689
