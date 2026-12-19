import Direct300.Schedule

namespace Direct300.S5478

def slice : Slice := ⟨19225737559, 19229087161, 63772729181, 63784373129, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209351 := by decide +kernel

def plan : Schedule 19225737559 19229087161 63772729181 63784373129 :=
  .leaf slice bounds.1

end Direct300.S5478
