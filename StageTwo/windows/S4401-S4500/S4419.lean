import Direct300.Schedule

namespace Direct300.S4419

def slice : Slice := ⟨15662343847, 15665725181, 51441786756, 51453430707, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211334 := by decide +kernel

def plan : Schedule 15662343847 15665725181 51441786756 51453430707 :=
  .leaf slice bounds.1

end Direct300.S4419
