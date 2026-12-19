import Direct300.Schedule

namespace Direct300.S5772

def slice : Slice := ⟨20209391592, 20212733560, 67196050304, 67207694254, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208873 := by decide +kernel

def plan : Schedule 20209391592 20212733560 67196050304 67207694254 :=
  .leaf slice bounds.1

end Direct300.S5772
