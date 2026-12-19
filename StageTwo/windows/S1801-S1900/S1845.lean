import Direct300.Schedule

namespace Direct300.S1845

def slice : Slice := ⟨6811012146, 6814529119, 21467583371, 21479228381, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219811 := by decide +kernel

def plan : Schedule 6811012146 6814529119 21467583371 21479228381 :=
  .leaf slice bounds.1

end Direct300.S1845
