import Direct300.Schedule

namespace Direct300.S5371

def slice : Slice := ⟨18867174652, 18870527144, 62526826591, 62538470543, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209531 := by decide +kernel

def plan : Schedule 18867174652 18870527144 62526826591 62538470543 :=
  .leaf slice bounds.1

end Direct300.S5371
