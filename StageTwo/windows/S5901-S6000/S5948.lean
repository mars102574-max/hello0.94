import Direct300.Schedule

namespace Direct300.S5948

def slice : Slice := ⟨20797193446, 20800531044, 69245385399, 69257029350, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208600 := by decide +kernel

def plan : Schedule 20797193446 20800531044 69245385399 69257029350 :=
  .leaf slice bounds.1

end Direct300.S5948
