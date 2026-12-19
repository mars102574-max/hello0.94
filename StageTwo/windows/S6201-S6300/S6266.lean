import Direct300.Schedule

namespace Direct300.S6266

def slice : Slice := ⟨21857341026, 21860671071, 72948161312, 72959805262, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208128 := by decide +kernel

def plan : Schedule 21857341026 21860671071 72948161312 72959805262 :=
  .leaf slice bounds.1

end Direct300.S6266
