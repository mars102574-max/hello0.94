import Direct300.Schedule

namespace Direct300.S0599

def slice : Slice := ⟨2336218424, 2339921838, 6965660311, 6977292280, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231464 := by decide +kernel

def plan : Schedule 2336218424 2339921838 6965660311 6977292280 :=
  .leaf slice bounds.1

end Direct300.S0599
