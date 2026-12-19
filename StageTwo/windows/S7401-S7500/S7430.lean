import Direct300.Schedule

namespace Direct300.S7430

def slice : Slice := ⟨25718842024, 25722147593, 86501718418, 86513362369, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206599 := by decide +kernel

def plan : Schedule 25718842024 25722147593 86501718418 86513362369 :=
  .leaf slice bounds.1

end Direct300.S7430
