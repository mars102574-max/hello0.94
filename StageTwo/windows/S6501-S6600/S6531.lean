import Direct300.Schedule

namespace Direct300.S6531

def slice : Slice := ⟨22739007265, 22742331328, 76033807902, 76045451854, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207754 := by decide +kernel

def plan : Schedule 22739007265 22742331328 76033807902 76045451854 :=
  .leaf slice bounds.1

end Direct300.S6531
