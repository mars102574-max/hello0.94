import Direct300.Schedule

namespace Direct300.S2422

def slice : Slice := ⟨8827222943, 8830696630, 28186753811, 28198398820, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217106 := by decide +kernel

def plan : Schedule 8827222943 8830696630 28186753811 28198398820 :=
  .leaf slice bounds.1

end Direct300.S2422
