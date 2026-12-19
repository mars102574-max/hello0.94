import Direct300.Schedule

namespace Direct300.S2840

def slice : Slice := ⟨10273894148, 10277342990, 33054367754, 33066012761, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 215553 := by decide +kernel

def plan : Schedule 10273894148 10277342990 33054367754 33066012761 :=
  .leaf slice bounds.1

end Direct300.S2840
