import Direct300.Schedule

namespace Direct300.S2706

def slice : Slice := ⟨9811247061, 9814703409, 31493936487, 31505581497, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216022 := by decide +kernel

def plan : Schedule 9811247061 9814703409 31493936487 31505581497 :=
  .leaf slice bounds.1

end Direct300.S2706
