import Direct300.Schedule

namespace Direct300.S1238

def slice : Slice := ⟨4657760261, 4661342647, 14399062648, 14410707658, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223900 := by decide +kernel

def plan : Schedule 4657760261 4661342647 14399062648 14410707658 :=
  .leaf slice bounds.1

end Direct300.S1238
