import Direct300.Schedule

namespace Direct300.S8388

def slice : Slice := ⟨28877162607, 28880450968, 97656621949, 97668265898, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205523 := by decide +kernel

def plan : Schedule 28877162607 28880450968 97656621949 97668265898 :=
  .leaf slice bounds.1

end Direct300.S8388
