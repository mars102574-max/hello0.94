import Direct300.Schedule

namespace Direct300.S6106

def slice : Slice := ⟨21324233643, 21327567435, 71085129404, 71096773356, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208362 := by decide +kernel

def plan : Schedule 21324233643 21327567435 71085129404 71096773356 :=
  .leaf slice bounds.1

end Direct300.S6106
