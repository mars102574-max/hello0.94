import Direct300.Schedule

namespace Direct300.S7291

def slice : Slice := ⟨25259179882, 25262488147, 84883209450, 84894853402, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206767 := by decide +kernel

def plan : Schedule 25259179882 25262488147 84883209450 84894853402 :=
  .leaf slice bounds.1

end Direct300.S7291
