import Direct300.Schedule

namespace Direct300.S2776

def slice : Slice := ⟨10053053800, 10056506178, 32309087147, 32320732157, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215774 := by decide +kernel

def plan : Schedule 10053053800 10056506178 32309087147 32320732157 :=
  .leaf slice bounds.1

end Direct300.S2776
