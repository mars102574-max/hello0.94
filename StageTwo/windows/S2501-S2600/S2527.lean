import Direct300.Schedule

namespace Direct300.S2527

def slice : Slice := ⟨9191611248, 9195078278, 29409479801, 29421124810, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216690 := by decide +kernel

def plan : Schedule 9191611248 9195078278 29409479801 29421124810 :=
  .leaf slice bounds.1

end Direct300.S2527
