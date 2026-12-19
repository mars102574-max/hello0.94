import Direct300.Schedule

namespace Direct300.S0111

def slice : Slice := ⟨470208114, 474243924, 1282000283, 1293648797, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 252239 := by decide +kernel

def plan : Schedule 470208114 474243924 1282000283 1293648797 :=
  .leaf slice bounds.1

end Direct300.S0111
