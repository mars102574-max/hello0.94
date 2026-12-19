import Direct300.Schedule

namespace Direct300.S6525

def slice : Slice := ⟨22719062428, 22722386623, 75963944206, 75975588156, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207763 := by decide +kernel

def plan : Schedule 22719062428 22722386623 75963944206 75975588156 :=
  .leaf slice bounds.1

end Direct300.S6525
