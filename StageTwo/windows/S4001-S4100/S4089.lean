import Direct300.Schedule

namespace Direct300.S4089

def slice : Slice := ⟨14544522261, 14547915513, 47598984529, 47610629537, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212079 := by decide +kernel

def plan : Schedule 14544522261 14547915513 47598984529 47610629537 :=
  .leaf slice bounds.1

end Direct300.S4089
