import Direct300.Schedule

namespace Direct300.S7418

def slice : Slice := ⟨25679173697, 25682479497, 86361991025, 86373634976, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206613 := by decide +kernel

def plan : Schedule 25679173697 25682479497 86361991025 86373634976 :=
  .leaf slice bounds.1

end Direct300.S7418
