import Direct300.Schedule

namespace Direct300.S1603

def slice : Slice := ⟨5957207154, 5960746909, 18649491088, 18661136098, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221235 := by decide +kernel

def plan : Schedule 5957207154 5960746909 18649491088 18661136098 :=
  .leaf slice bounds.1

end Direct300.S1603
