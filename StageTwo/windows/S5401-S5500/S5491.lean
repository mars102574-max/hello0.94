import Direct300.Schedule

namespace Direct300.S5491

def slice : Slice := ⟨19269280304, 19272629560, 63924100519, 63935744472, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 209329 := by decide +kernel

def plan : Schedule 19269280304 19272629560 63924100519 63935744472 :=
  .leaf slice bounds.1

end Direct300.S5491
