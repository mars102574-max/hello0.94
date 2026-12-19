import Direct300.Schedule

namespace Direct300.S4384

def slice : Slice := ⟨15543975854, 15547358373, 51034248530, 51045892477, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211408 := by decide +kernel

def plan : Schedule 15543975854 15547358373 51034248530 51045892477 :=
  .leaf slice bounds.1

end Direct300.S4384
