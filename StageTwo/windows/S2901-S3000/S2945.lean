import Direct300.Schedule

namespace Direct300.S2945

def slice : Slice := ⟨10635728587, 10639171813, 34277093741, 34288738751, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215202 := by decide +kernel

def plan : Schedule 10635728587 10639171813 34277093741 34288738751 :=
  .leaf slice bounds.1

end Direct300.S2945
