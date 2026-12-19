import Direct300.Schedule

namespace Direct300.S1276

def slice : Slice := ⟨4793797152, 4797374498, 14841573005, 14853218015, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223585 := by decide +kernel

def plan : Schedule 4793797152 4797374498 14841573005 14853218015 :=
  .leaf slice bounds.1

end Direct300.S1276
