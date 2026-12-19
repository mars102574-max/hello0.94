import Direct300.Schedule

namespace Direct300.S5100

def slice : Slice := ⟨17957624572, 17960984670, 59371316303, 59382960251, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210007 := by decide +kernel

def plan : Schedule 17957624572 17960984670 59371316303 59382960251 :=
  .leaf slice bounds.1

end Direct300.S5100
