import Direct300.Schedule

namespace Direct300.S0023

def slice : Slice := ⟨104096693, 108511808, 258833337, 270528772, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 275945 := by decide +kernel

def plan : Schedule 104096693 108511808 258833337 270528772 :=
  .leaf slice bounds.1

end Direct300.S0023
