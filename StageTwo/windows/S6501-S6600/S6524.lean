import Direct300.Schedule

namespace Direct300.S6524

def slice : Slice := ⟨22715738212, 22719062428, 75952300258, 75963944206, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207764 := by decide +kernel

def plan : Schedule 22715738212 22719062428 75952300258 75963944206 :=
  .leaf slice bounds.1

end Direct300.S6524
