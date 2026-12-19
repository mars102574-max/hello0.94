import Direct300.Schedule

namespace Direct300.S8300

def slice : Slice := ⟨28587720670, 28591010521, 96631954401, 96643598353, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205616 := by decide +kernel

def plan : Schedule 28587720670 28591010521 96631954401 96643598353 :=
  .leaf slice bounds.1

end Direct300.S8300
