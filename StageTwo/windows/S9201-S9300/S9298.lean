import Direct300.Schedule

namespace Direct300.S9298

def slice : Slice := ⟨31862868732, 31866142616, 108252615908, 108264259857, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204618 := by decide +kernel

def plan : Schedule 31862868732 31866142616 108252615908 108264259857 :=
  .leaf slice bounds.1

end Direct300.S9298
