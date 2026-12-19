import Direct300.Schedule

namespace Direct300.S4407

def slice : Slice := ⟨15621765209, 15625146948, 51302059364, 51313703313, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211359 := by decide +kernel

def plan : Schedule 15621765209 15625146948 51302059364 51313703313 :=
  .leaf slice bounds.1

end Direct300.S4407
