import Direct300.Schedule

namespace Direct300.S5885

def slice : Slice := ⟨20586875365, 20590214511, 68511816587, 68523460538, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208697 := by decide +kernel

def plan : Schedule 20586875365 20590214511 68511816587 68523460538 :=
  .leaf slice bounds.1

end Direct300.S5885
