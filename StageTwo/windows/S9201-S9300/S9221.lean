import Direct300.Schedule

namespace Direct300.S9221

def slice : Slice := ⟨31610734346, 31614009394, 107356031805, 107367675754, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204691 := by decide +kernel

def plan : Schedule 31610734346 31614009394 107356031805 107367675754 :=
  .leaf slice bounds.1

end Direct300.S9221
