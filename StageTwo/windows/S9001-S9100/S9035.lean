import Direct300.Schedule

namespace Direct300.S9035

def slice : Slice := ⟨31001309326, 31004587230, 105190257216, 105201901164, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204869 := by decide +kernel

def plan : Schedule 31001309326 31004587230 105190257216 105201901164 :=
  .leaf slice bounds.1

end Direct300.S9035
