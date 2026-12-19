import Direct300.Schedule

namespace Direct300.S1892

def slice : Slice := ⟨6976216359, 6979729286, 22014898813, 22026543823, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219558 := by decide +kernel

def plan : Schedule 6976216359 6979729286 22014898813 22026543823 :=
  .leaf slice bounds.1

end Direct300.S1892
