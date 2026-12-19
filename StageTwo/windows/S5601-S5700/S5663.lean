import Direct300.Schedule

namespace Direct300.S5663

def slice : Slice := ⟨19844964690, 19848309438, 65926859819, 65938503767, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209047 := by decide +kernel

def plan : Schedule 19844964690 19848309438 65926859819 65938503767 :=
  .leaf slice bounds.1

end Direct300.S5663
