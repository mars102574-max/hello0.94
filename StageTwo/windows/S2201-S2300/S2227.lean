import Direct300.Schedule

namespace Direct300.S2227

def slice : Slice := ⟨8148576066, 8152062993, 25915976971, 25927621980, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217933 := by decide +kernel

def plan : Schedule 8148576066 8152062993 25915976971 25927621980 :=
  .leaf slice bounds.1

end Direct300.S2227
