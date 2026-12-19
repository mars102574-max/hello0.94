import Direct300.Schedule

namespace Direct300.S5320

def slice : Slice := ⟨18696161265, 18699515155, 61932985174, 61944629121, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209619 := by decide +kernel

def plan : Schedule 18696161265 18699515155 61932985174 61944629121 :=
  .leaf slice bounds.1

end Direct300.S5320
