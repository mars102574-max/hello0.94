import Direct300.Schedule

namespace Direct300.S1847

def slice : Slice := ⟨6818046004, 6821562802, 21490873391, 21502518400, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219800 := by decide +kernel

def plan : Schedule 6818046004 6821562802 21490873391 21502518400 :=
  .leaf slice bounds.1

end Direct300.S1847
