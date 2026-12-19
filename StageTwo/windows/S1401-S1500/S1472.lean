import Direct300.Schedule

namespace Direct300.S1472

def slice : Slice := ⟨5492592333, 5496146044, 17123994854, 17135639864, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222107 := by decide +kernel

def plan : Schedule 5492592333 5496146044 17123994854 17135639864 :=
  .leaf slice bounds.1

end Direct300.S1472
