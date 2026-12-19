import Direct300.Schedule

namespace Direct300.S2136

def slice : Slice := ⟨7830963537, 7834457082, 24856281114, 24867926123, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218347 := by decide +kernel

def plan : Schedule 7830963537 7834457082 24856281114 24867926123 :=
  .leaf slice bounds.1

end Direct300.S2136
