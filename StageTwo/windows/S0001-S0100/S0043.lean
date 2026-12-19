import Direct300.Schedule

namespace Direct300.S0043

def slice : Slice := ⟨190772321, 195034816, 492742029, 504437463, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 266406 := by decide +kernel

def plan : Schedule 190772321 195034816 492742029 504437463 :=
  .leaf slice bounds.1

end Direct300.S0043
