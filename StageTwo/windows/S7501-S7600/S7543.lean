import Direct300.Schedule

namespace Direct300.S7543

def slice : Slice := ⟨26092250523, 26095553941, 87817484702, 87829128652, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206464 := by decide +kernel

def plan : Schedule 26092250523 26095553941 87817484702 87829128652 :=
  .leaf slice bounds.1

end Direct300.S7543
