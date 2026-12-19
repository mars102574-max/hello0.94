import Direct300.Schedule

namespace Direct300.S4420

def slice : Slice := ⟨15665725181, 15669106481, 51453430707, 51465074656, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211332 := by decide +kernel

def plan : Schedule 15665725181 15669106481 51453430707 51465074656 :=
  .leaf slice bounds.1

end Direct300.S4420
