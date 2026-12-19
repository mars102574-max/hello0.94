import Direct300.Schedule

namespace Direct300.S1003

def slice : Slice := ⟨3812645831, 3816259614, 11664976036, 11676608006, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225862 := by decide +kernel

def plan : Schedule 3812645831 3816259614 11664976036 11676608006 :=
  .leaf slice bounds.1

end Direct300.S1003
