import Direct300.Schedule

namespace Direct300.S2660

def slice : Slice := ⟨9652192506, 9655651523, 30958266056, 30969911062, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 216189 := by decide +kernel

def plan : Schedule 9652192506 9655651523 30958266056 30969911062 :=
  .leaf slice bounds.1

end Direct300.S2660
