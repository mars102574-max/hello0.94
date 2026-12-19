import Direct300.Schedule

namespace Direct300.S0222

def slice : Slice := ⟨909536812, 913435324, 2575314366, 2586974630, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 243657 := by decide +kernel

def plan : Schedule 909536812 913435324 2575314366 2586974630 :=
  .leaf slice bounds.1

end Direct300.S0222
