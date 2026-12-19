import Direct300.Schedule

namespace Direct300.S6530

def slice : Slice := ⟨22735683181, 22739007265, 76022163954, 76033807902, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207756 := by decide +kernel

def plan : Schedule 22735683181 22739007265 76022163954 76033807902 :=
  .leaf slice bounds.1

end Direct300.S6530
