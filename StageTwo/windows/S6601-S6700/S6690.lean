import Direct300.Schedule

namespace Direct300.S6690

def slice : Slice := ⟨23267258256, 23270578854, 77885195857, 77896839808, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207538 := by decide +kernel

def plan : Schedule 23267258256 23270578854 77885195857 77896839808 :=
  .leaf slice bounds.1

end Direct300.S6690
