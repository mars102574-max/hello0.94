import Direct300.Schedule

namespace Direct300.S0801

def slice : Slice := ⟨3078905040, 3082557403, 9315318173, 9326950141, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228273 := by decide +kernel

def plan : Schedule 3078905040 3082557403 9315318173 9326950141 :=
  .leaf slice bounds.1

end Direct300.S0801
