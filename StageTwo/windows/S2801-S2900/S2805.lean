import Direct300.Schedule

namespace Direct300.S2805

def slice : Slice := ⟨10153150133, 10156600898, 32646792420, 32658437430, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215673 := by decide +kernel

def plan : Schedule 10153150133 10156600898 32646792420 32658437430 :=
  .leaf slice bounds.1

end Direct300.S2805
