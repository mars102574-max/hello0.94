import Direct300.Schedule

namespace Direct300.S1385

def slice : Slice := ⟨5182982609, 5186546359, 16110879033, 16122524043, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222735 := by decide +kernel

def plan : Schedule 5182982609 5186546359 16110879033 16122524043 :=
  .leaf slice bounds.1

end Direct300.S1385
