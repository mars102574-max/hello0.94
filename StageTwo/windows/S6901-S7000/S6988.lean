import Direct300.Schedule

namespace Direct300.S6988

def slice : Slice := ⟨24255859536, 24259173875, 81355092781, 81366736732, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207147 := by decide +kernel

def plan : Schedule 24255859536 24259173875 81355092781 81366736732 :=
  .leaf slice bounds.1

end Direct300.S6988
