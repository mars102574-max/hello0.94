import Direct300.Schedule

namespace Direct300.S7434

def slice : Slice := ⟨25732064185, 25735369677, 86548294216, 86559938164, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206594 := by decide +kernel

def plan : Schedule 25732064185 25735369677 86548294216 86559938164 :=
  .leaf slice bounds.1

end Direct300.S7434
