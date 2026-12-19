import Direct300.Schedule

namespace Direct300.S0130

def slice : Slice := ⟨546581655, 550584383, 1503322042, 1514970554, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 250171 := by decide +kernel

def plan : Schedule 546581655 550584383 1503322042 1514970554 :=
  .leaf slice bounds.1

end Direct300.S0130
