import Direct300.Schedule

namespace Direct300.S6406

def slice : Slice := ⟨22323324422, 22326651273, 74578314226, 74589958176, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207929 := by decide +kernel

def plan : Schedule 22323324422 22326651273 74578314226 74589958176 :=
  .leaf slice bounds.1

end Direct300.S6406
