import Direct300.Schedule

namespace Direct300.S2322

def slice : Slice := ⟨8479521516, 8483001842, 27022252868, 27033897878, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217521 := by decide +kernel

def plan : Schedule 8479521516 8483001842 27022252868 27033897878 :=
  .leaf slice bounds.1

end Direct300.S2322
