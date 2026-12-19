import Direct300.Schedule

namespace Direct300.S2452

def slice : Slice := ⟨8931405456, 8934877210, 28536104092, 28547749103, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216985 := by decide +kernel

def plan : Schedule 8931405456 8934877210 28536104092 28547749103 :=
  .leaf slice bounds.1

end Direct300.S2452
