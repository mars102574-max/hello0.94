import Direct300.Schedule

namespace Direct300.S0630

def slice : Slice := ⟨2450888540, 2454582991, 7326251367, 7337883337, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230904 := by decide +kernel

def plan : Schedule 2450888540 2454582991 7326251367 7337883337 :=
  .leaf slice bounds.1

end Direct300.S0630
