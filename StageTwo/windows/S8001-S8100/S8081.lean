import Direct300.Schedule

namespace Direct300.S8081

def slice : Slice := ⟨27866829317, 27870122951, 94081929481, 94093573434, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205853 := by decide +kernel

def plan : Schedule 27866829317 27870122951 94081929481 94093573434 :=
  .leaf slice bounds.1

end Direct300.S8081
