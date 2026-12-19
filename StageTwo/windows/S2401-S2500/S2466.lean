import Direct300.Schedule

namespace Direct300.S2466

def slice : Slice := ⟨8980004193, 8983475053, 28699134226, 28710779236, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216929 := by decide +kernel

def plan : Schedule 8980004193 8983475053 28699134226 28710779236 :=
  .leaf slice bounds.1

end Direct300.S2466
