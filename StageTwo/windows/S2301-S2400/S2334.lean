import Direct300.Schedule

namespace Direct300.S2334

def slice : Slice := ⟨8521280950, 8524760463, 27161992982, 27173637992, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217470 := by decide +kernel

def plan : Schedule 8521280950 8524760463 27161992982 27173637992 :=
  .leaf slice bounds.1

end Direct300.S2334
