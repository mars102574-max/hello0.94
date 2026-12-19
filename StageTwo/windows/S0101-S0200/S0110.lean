import Direct300.Schedule

namespace Direct300.S0110

def slice : Slice := ⟨466170393, 470208114, 1270351771, 1282000283, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 252358 := by decide +kernel

def plan : Schedule 466170393 470208114 1270351771 1282000283 :=
  .leaf slice bounds.1

end Direct300.S0110
