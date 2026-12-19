import Direct300.Schedule

namespace Direct300.S0629

def slice : Slice := ⟨2447193807, 2450888540, 7314619396, 7326251367, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230921 := by decide +kernel

def plan : Schedule 2447193807 2450888540 7314619396 7326251367 :=
  .leaf slice bounds.1

end Direct300.S0629
