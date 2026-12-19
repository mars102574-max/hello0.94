import Direct300.Schedule

namespace Direct300.S6205

def slice : Slice := ⟨21654164468, 21657495929, 72237880398, 72249524347, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208217 := by decide +kernel

def plan : Schedule 21654164468 21657495929 72237880398 72249524347 :=
  .leaf slice bounds.1

end Direct300.S6205
