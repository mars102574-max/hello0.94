import Direct300.Schedule

namespace Direct300.S5535

def slice : Slice := ⟨19416622401, 19419970488, 64436434297, 64448078243, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209256 := by decide +kernel

def plan : Schedule 19416622401 19419970488 64436434297 64448078243 :=
  .leaf slice bounds.1

end Direct300.S5535
