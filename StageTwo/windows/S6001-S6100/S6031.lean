import Direct300.Schedule

namespace Direct300.S6031

def slice : Slice := ⟨21074131294, 21077466878, 70211833202, 70223477149, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208474 := by decide +kernel

def plan : Schedule 21074131294 21077466878 70211833202 70223477149 :=
  .leaf slice bounds.1

end Direct300.S6031
