import Direct300.Schedule

namespace Direct300.S6689

def slice : Slice := ⟨23263937637, 23267258256, 77873551909, 77885195857, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207539 := by decide +kernel

def plan : Schedule 23263937637 23267258256 77873551909 77885195857 :=
  .leaf slice bounds.1

end Direct300.S6689
