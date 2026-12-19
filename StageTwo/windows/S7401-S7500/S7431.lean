import Direct300.Schedule

namespace Direct300.S7431

def slice : Slice := ⟨25722147593, 25725453143, 86513362369, 86525006318, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206597 := by decide +kernel

def plan : Schedule 25722147593 25725453143 86513362369 86525006318 :=
  .leaf slice bounds.1

end Direct300.S7431
