import Direct300.Schedule

namespace Direct300.S0213

def slice : Slice := ⟨874409629, 878316310, 2470371969, 2482032233, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 244168 := by decide +kernel

def plan : Schedule 874409629 878316310 2470371969 2482032233 :=
  .leaf slice bounds.1

end Direct300.S0213
