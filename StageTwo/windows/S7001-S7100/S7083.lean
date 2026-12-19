import Direct300.Schedule

namespace Direct300.S7083

def slice : Slice := ⟨24570630547, 24573942951, 82461267974, 82472911924, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207026 := by decide +kernel

def plan : Schedule 24570630547 24573942951 82461267974 82472911924 :=
  .leaf slice bounds.1

end Direct300.S7083
