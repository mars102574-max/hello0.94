import Direct300.Schedule

namespace Direct300.S2135

def slice : Slice := ⟨7827469918, 7830963537, 24844636106, 24856281114, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218352 := by decide +kernel

def plan : Schedule 7827469918 7830963537 24844636106 24856281114 :=
  .leaf slice bounds.1

end Direct300.S2135
