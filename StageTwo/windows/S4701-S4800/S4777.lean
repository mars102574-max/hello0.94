import Direct300.Schedule

namespace Direct300.S4777

def slice : Slice := ⟨16870766139, 16874135898, 55610320647, 55621964594, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210610 := by decide +kernel

def plan : Schedule 16870766139 16874135898 55610320647 55621964594 :=
  .leaf slice bounds.1

end Direct300.S4777
