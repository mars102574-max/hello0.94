import Direct300.Schedule

namespace Direct300.S6196

def slice : Slice := ⟨21624180269, 21627511940, 72133084853, 72144728802, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208230 := by decide +kernel

def plan : Schedule 21624180269 21627511940 72133084853 72144728802 :=
  .leaf slice bounds.1

end Direct300.S6196
