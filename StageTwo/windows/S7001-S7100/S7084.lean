import Direct300.Schedule

namespace Direct300.S7084

def slice : Slice := ⟨24573942951, 24577255335, 82472911924, 82484555875, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207024 := by decide +kernel

def plan : Schedule 24573942951 24577255335 82472911924 82484555875 :=
  .leaf slice bounds.1

end Direct300.S7084
