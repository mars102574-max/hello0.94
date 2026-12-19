import Direct300.Schedule

namespace Direct300.S6369

def slice : Slice := ⟨22200215063, 22203542751, 74147488099, 74159132051, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207981 := by decide +kernel

def plan : Schedule 22200215063 22203542751 74147488099 74159132051 :=
  .leaf slice bounds.1

end Direct300.S6369
