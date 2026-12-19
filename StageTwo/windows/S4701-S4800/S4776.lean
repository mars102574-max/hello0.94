import Direct300.Schedule

namespace Direct300.S4776

def slice : Slice := ⟨16867396348, 16870766139, 55598676696, 55610320647, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210612 := by decide +kernel

def plan : Schedule 16867396348 16870766139 55598676696 55610320647 :=
  .leaf slice bounds.1

end Direct300.S4776
