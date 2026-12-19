import Direct300.Schedule

namespace Direct300.S2925

def slice : Slice := ⟨10566853032, 10570297310, 34044193554, 34055838562, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215268 := by decide +kernel

def plan : Schedule 10566853032 10570297310 34044193554 34055838562 :=
  .leaf slice bounds.1

end Direct300.S2925
