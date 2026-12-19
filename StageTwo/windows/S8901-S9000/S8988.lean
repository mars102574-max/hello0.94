import Direct300.Schedule

namespace Direct300.S8988

def slice : Slice := ⟨30847230272, 30850508908, 104642991594, 104654635543, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204915 := by decide +kernel

def plan : Schedule 30847230272 30850508908 104642991594 104654635543 :=
  .leaf slice bounds.1

end Direct300.S8988
