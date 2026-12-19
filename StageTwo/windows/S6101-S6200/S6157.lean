import Direct300.Schedule

namespace Direct300.S6157

def slice : Slice := ⟨21494226822, 21497559408, 71678970826, 71690614776, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208287 := by decide +kernel

def plan : Schedule 21494226822 21497559408 71678970826 71690614776 :=
  .leaf slice bounds.1

end Direct300.S6157
