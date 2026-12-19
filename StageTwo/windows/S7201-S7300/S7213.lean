import Direct300.Schedule

namespace Direct300.S7213

def slice : Slice := ⟨25001074651, 25004384453, 83974981396, 83986625348, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206863 := by decide +kernel

def plan : Schedule 25001074651 25004384453 83974981396 83986625348 :=
  .leaf slice bounds.1

end Direct300.S7213
