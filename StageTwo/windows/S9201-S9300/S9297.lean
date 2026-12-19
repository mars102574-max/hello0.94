import Direct300.Schedule

namespace Direct300.S9297

def slice : Slice := ⟨31859594834, 31862868732, 108240971960, 108252615908, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204619 := by decide +kernel

def plan : Schedule 31859594834 31862868732 108240971960 108252615908 :=
  .leaf slice bounds.1

end Direct300.S9297
