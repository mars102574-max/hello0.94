import Direct300.Schedule

namespace Direct300.S1935

def slice : Slice := ⟨7127196147, 7130705467, 22515634218, 22527279228, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219333 := by decide +kernel

def plan : Schedule 7127196147 7130705467 22515634218 22527279228 :=
  .leaf slice bounds.1

end Direct300.S1935
