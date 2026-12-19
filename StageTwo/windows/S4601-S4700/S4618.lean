import Direct300.Schedule

namespace Direct300.S4618

def slice : Slice := ⟨16334575198, 16337949978, 53758932690, 53770576641, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210924 := by decide +kernel

def plan : Schedule 16334575198 16337949978 53758932690 53770576641 :=
  .leaf slice bounds.1

end Direct300.S4618
