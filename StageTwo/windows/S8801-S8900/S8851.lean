import Direct300.Schedule

namespace Direct300.S8851

def slice : Slice := ⟨30397908670, 30401189464, 103047770523, 103059414475, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205050 := by decide +kernel

def plan : Schedule 30397908670 30401189464 103047770523 103059414475 :=
  .leaf slice bounds.1

end Direct300.S8851
