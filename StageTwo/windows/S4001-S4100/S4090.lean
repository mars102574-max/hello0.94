import Direct300.Schedule

namespace Direct300.S4090

def slice : Slice := ⟨14547915513, 14551308729, 47610629537, 47622274547, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212076 := by decide +kernel

def plan : Schedule 14547915513 14551308729 47610629537 47622274547 :=
  .leaf slice bounds.1

end Direct300.S4090
