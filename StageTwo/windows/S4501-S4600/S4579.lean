import Direct300.Schedule

namespace Direct300.S4579

def slice : Slice := ⟨16202933631, 16206309670, 53304818665, 53316462611, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 211003 := by decide +kernel

def plan : Schedule 16202933631 16206309670 53304818665 53316462611 :=
  .leaf slice bounds.1

end Direct300.S4579
