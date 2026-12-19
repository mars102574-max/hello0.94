import Direct300.Schedule

namespace Direct300.S0263

def slice : Slice := ⟨1068692769, 1072558182, 3053385280, 3065045546, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 241589 := by decide +kernel

def plan : Schedule 1068692769 1072558182 3053385280 3065045546 :=
  .leaf slice bounds.1

end Direct300.S0263
