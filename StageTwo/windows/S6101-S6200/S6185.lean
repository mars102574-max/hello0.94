import Direct300.Schedule

namespace Direct300.S6185

def slice : Slice := ⟨21587530343, 21590862272, 72005001409, 72016645360, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208246 := by decide +kernel

def plan : Schedule 21587530343 21590862272 72005001409 72016645360 :=
  .leaf slice bounds.1

end Direct300.S6185
