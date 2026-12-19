import Direct300.Schedule

namespace Direct300.S1556

def slice : Slice := ⟨5790722672, 5794267286, 18102175647, 18113820657, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221539 := by decide +kernel

def plan : Schedule 5790722672 5794267286 18102175647 18113820657 :=
  .leaf slice bounds.1

end Direct300.S1556
