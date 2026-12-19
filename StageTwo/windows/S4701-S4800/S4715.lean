import Direct300.Schedule

namespace Direct300.S4715

def slice : Slice := ⟨16661780209, 16665151904, 54888395782, 54900039730, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210731 := by decide +kernel

def plan : Schedule 16661780209 16665151904 54888395782 54900039730 :=
  .leaf slice bounds.1

end Direct300.S4715
