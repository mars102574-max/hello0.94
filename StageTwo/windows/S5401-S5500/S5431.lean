import Direct300.Schedule

namespace Direct300.S5431

def slice : Slice := ⟨19068276026, 19071626890, 63225463558, 63237107508, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209429 := by decide +kernel

def plan : Schedule 19068276026 19071626890 63225463558 63237107508 :=
  .leaf slice bounds.1

end Direct300.S5431
