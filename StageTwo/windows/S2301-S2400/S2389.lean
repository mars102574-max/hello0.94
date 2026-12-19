import Direct300.Schedule

namespace Direct300.S2389

def slice : Slice := ⟨8712554682, 8716030527, 27802468498, 27814113509, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217241 := by decide +kernel

def plan : Schedule 8712554682 8716030527 27802468498 27814113509 :=
  .leaf slice bounds.1

end Direct300.S2389
