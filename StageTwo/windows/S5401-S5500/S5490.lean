import Direct300.Schedule

namespace Direct300.S5490

def slice : Slice := ⟨19265931023, 19269280304, 63912456574, 63924100519, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 209331 := by decide +kernel

def plan : Schedule 19265931023 19269280304 63912456574 63924100519 :=
  .leaf slice bounds.1

end Direct300.S5490
