import Direct300.Schedule

namespace Direct300.S7429

def slice : Slice := ⟨25715536436, 25718842024, 86490074470, 86501718418, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206600 := by decide +kernel

def plan : Schedule 25715536436 25718842024 86490074470 86501718418 :=
  .leaf slice bounds.1

end Direct300.S7429
