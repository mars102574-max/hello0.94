import Direct300.Schedule

namespace Direct300.S1846

def slice : Slice := ⟨6814529119, 6818046004, 21479228381, 21490873391, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219806 := by decide +kernel

def plan : Schedule 6814529119 6818046004 21479228381 21490873391 :=
  .leaf slice bounds.1

end Direct300.S1846
