import Direct300.Schedule

namespace Direct300.S2185

def slice : Slice := ⟨8002060469, 8005550413, 25426886577, 25438531586, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218122 := by decide +kernel

def plan : Schedule 8002060469 8005550413 25426886577 25438531586 :=
  .leaf slice bounds.1

end Direct300.S2185
