import Direct300.Schedule

namespace Direct300.S7023

def slice : Slice := ⟨24371849202, 24375162824, 81762631012, 81774274959, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207102 := by decide +kernel

def plan : Schedule 24371849202 24375162824 81762631012 81774274959 :=
  .leaf slice bounds.1

end Direct300.S7023
