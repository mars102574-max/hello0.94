import Direct300.Schedule

namespace Direct300.S1623

def slice : Slice := ⟨6027983010, 6031520744, 18882391278, 18894036287, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221109 := by decide +kernel

def plan : Schedule 6027983010 6031520744 18882391278 18894036287 :=
  .leaf slice bounds.1

end Direct300.S1623
