import Direct300.Schedule

namespace Direct300.S9036

def slice : Slice := ⟨31004587230, 31007865119, 105201901164, 105213545114, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204869 := by decide +kernel

def plan : Schedule 31004587230 31007865119 105201901164 105213545114 :=
  .leaf slice bounds.1

end Direct300.S9036
