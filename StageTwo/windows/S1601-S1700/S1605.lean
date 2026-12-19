import Direct300.Schedule

namespace Direct300.S1605

def slice : Slice := ⟨5964286562, 5967826114, 18672781107, 18684426117, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221222 := by decide +kernel

def plan : Schedule 5964286562 5967826114 18672781107 18684426117 :=
  .leaf slice bounds.1

end Direct300.S1605
