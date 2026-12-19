import Direct300.Schedule

namespace Direct300.S8963

def slice : Slice := ⟨30765259286, 30768538313, 104351892860, 104363536808, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204940 := by decide +kernel

def plan : Schedule 30765259286 30768538313 104351892860 104363536808 :=
  .leaf slice bounds.1

end Direct300.S8963
