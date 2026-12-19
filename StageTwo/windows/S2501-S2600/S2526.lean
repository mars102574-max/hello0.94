import Direct300.Schedule

namespace Direct300.S2526

def slice : Slice := ⟨9188144155, 9191611248, 29397834790, 29409479801, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216694 := by decide +kernel

def plan : Schedule 9188144155 9191611248 29397834790 29409479801 :=
  .leaf slice bounds.1

end Direct300.S2526
