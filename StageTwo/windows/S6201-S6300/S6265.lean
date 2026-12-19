import Direct300.Schedule

namespace Direct300.S6265

def slice : Slice := ⟨21854010958, 21857341026, 72936517362, 72948161312, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208130 := by decide +kernel

def plan : Schedule 21854010958 21857341026 72936517362 72948161312 :=
  .leaf slice bounds.1

end Direct300.S6265
