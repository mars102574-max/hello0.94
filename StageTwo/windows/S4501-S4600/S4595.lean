import Direct300.Schedule

namespace Direct300.S4595

def slice : Slice := ⟨16256946374, 16260321896, 53491121852, 53502765804, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210971 := by decide +kernel

def plan : Schedule 16256946374 16260321896 53491121852 53502765804 :=
  .leaf slice bounds.1

end Direct300.S4595
