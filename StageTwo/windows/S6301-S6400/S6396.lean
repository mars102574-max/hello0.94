import Direct300.Schedule

namespace Direct300.S6396

def slice : Slice := ⟨22290054674, 22293381751, 74461874732, 74473518683, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207943 := by decide +kernel

def plan : Schedule 22290054674 22293381751 74461874732 74473518683 :=
  .leaf slice bounds.1

end Direct300.S6396
