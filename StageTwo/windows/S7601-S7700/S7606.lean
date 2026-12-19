import Direct300.Schedule

namespace Direct300.S7606

def slice : Slice := ⟨26300329073, 26303631307, 88551053513, 88562697465, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206390 := by decide +kernel

def plan : Schedule 26300329073 26303631307 88551053513 88562697465 :=
  .leaf slice bounds.1

end Direct300.S7606
