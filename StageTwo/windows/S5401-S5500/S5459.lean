import Direct300.Schedule

namespace Direct300.S5459

def slice : Slice := ⟨19162090035, 19165440146, 63551494140, 63563138092, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209382 := by decide +kernel

def plan : Schedule 19162090035 19165440146 63551494140 63563138092 :=
  .leaf slice bounds.1

end Direct300.S5459
