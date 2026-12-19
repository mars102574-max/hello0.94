import Direct300.Schedule

namespace Direct300.S0274

def slice : Slice := ⟨1111172396, 1115029891, 3181648210, 3193308477, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 241094 := by decide +kernel

def plan : Schedule 1111172396 1115029891 3181648210 3193308477 :=
  .leaf slice bounds.1

end Direct300.S0274
