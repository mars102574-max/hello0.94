import Direct300.Schedule

namespace Direct300.S3219

def slice : Slice := ⟨11577273793, 11580703331, 37467826325, 37479471335, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214347 := by decide +kernel

def plan : Schedule 11577273793 11580703331 37467826325 37479471335 :=
  .leaf slice bounds.1

end Direct300.S3219
