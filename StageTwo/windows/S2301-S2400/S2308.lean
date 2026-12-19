import Direct300.Schedule

namespace Direct300.S2308

def slice : Slice := ⟨8430789806, 8434271086, 26859222737, 26870867747, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217580 := by decide +kernel

def plan : Schedule 8430789806 8434271086 26859222737 26870867747 :=
  .leaf slice bounds.1

end Direct300.S2308
