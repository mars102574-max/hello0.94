import Direct300.Schedule

namespace Direct300.S2390

def slice : Slice := ⟨8716030527, 8719506305, 27814113509, 27825758517, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217237 := by decide +kernel

def plan : Schedule 8716030527 8719506305 27814113509 27825758517 :=
  .leaf slice bounds.1

end Direct300.S2390
