import Direct300.Schedule

namespace Direct300.S2681

def slice : Slice := ⟨9724819612, 9728277405, 31202811252, 31214456262, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216113 := by decide +kernel

def plan : Schedule 9724819612 9728277405 31202811252 31214456262 :=
  .leaf slice bounds.1

end Direct300.S2681
