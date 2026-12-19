import Direct300.Schedule

namespace Direct300.S1548

def slice : Slice := ⟨5762361969, 5765907426, 18009015570, 18020660579, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221592 := by decide +kernel

def plan : Schedule 5762361969 5765907426 18009015570 18020660579 :=
  .leaf slice bounds.1

end Direct300.S1548
