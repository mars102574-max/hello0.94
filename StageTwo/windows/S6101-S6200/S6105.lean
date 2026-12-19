import Direct300.Schedule

namespace Direct300.S6105

def slice : Slice := ⟨21320899828, 21324233643, 71073485456, 71085129404, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208364 := by decide +kernel

def plan : Schedule 21320899828 21324233643 71073485456 71085129404 :=
  .leaf slice bounds.1

end Direct300.S6105
