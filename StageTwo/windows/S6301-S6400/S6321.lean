import Direct300.Schedule

namespace Direct300.S6321

def slice : Slice := ⟨22040459311, 22043788092, 73588578527, 73600222477, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208049 := by decide +kernel

def plan : Schedule 22040459311 22043788092 73588578527 73600222477 :=
  .leaf slice bounds.1

end Direct300.S6321
