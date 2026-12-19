import Direct300.Schedule

namespace Direct300.S3220

def slice : Slice := ⟨11580703331, 11584132821, 37479471335, 37491116343, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214344 := by decide +kernel

def plan : Schedule 11580703331 11584132821 37479471335 37491116343 :=
  .leaf slice bounds.1

end Direct300.S3220
