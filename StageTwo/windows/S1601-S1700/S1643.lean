import Direct300.Schedule

namespace Direct300.S1643

def slice : Slice := ⟨6098718707, 6102254447, 19115291466, 19126936474, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220984 := by decide +kernel

def plan : Schedule 6098718707 6102254447 19115291466 19126936474 :=
  .leaf slice bounds.1

end Direct300.S1643
