import Direct300.Schedule

namespace Direct300.S6468

def slice : Slice := ⟨22529546685, 22532872145, 75300239090, 75311883039, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207842 := by decide +kernel

def plan : Schedule 22529546685 22532872145 75300239090 75311883039 :=
  .leaf slice bounds.1

end Direct300.S6468
