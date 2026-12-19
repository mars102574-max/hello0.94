import Direct300.Schedule

namespace Direct300.S2153

def slice : Slice := ⟨7890343715, 7893836000, 25054246276, 25065891283, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218268 := by decide +kernel

def plan : Schedule 7890343715 7893836000 25054246276 25065891283 :=
  .leaf slice bounds.1

end Direct300.S2153
