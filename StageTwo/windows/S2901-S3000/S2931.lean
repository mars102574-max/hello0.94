import Direct300.Schedule

namespace Direct300.S2931

def slice : Slice := ⟨10587517911, 10590961873, 34114063610, 34125708620, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215248 := by decide +kernel

def plan : Schedule 10587517911 10590961873 34114063610 34125708620 :=
  .leaf slice bounds.1

end Direct300.S2931
