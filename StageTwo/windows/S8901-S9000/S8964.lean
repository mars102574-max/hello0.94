import Direct300.Schedule

namespace Direct300.S8964

def slice : Slice := ⟨30768538313, 30771817324, 104363536808, 104375180755, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204939 := by decide +kernel

def plan : Schedule 30768538313 30771817324 104363536808 104375180755 :=
  .leaf slice bounds.1

end Direct300.S8964
