import Direct300.Schedule

namespace Direct300.S7359

def slice : Slice := ⟨25484097388, 25487404327, 85674998010, 85686641959, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206684 := by decide +kernel

def plan : Schedule 25484097388 25487404327 85674998010 85686641959 :=
  .leaf slice bounds.1

end Direct300.S7359
