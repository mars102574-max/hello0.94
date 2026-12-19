import Direct300.Schedule

namespace Direct300.S1460

def slice : Slice := ⟨5449939068, 5453494125, 16984254739, 16995899750, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222192 := by decide +kernel

def plan : Schedule 5449939068 5453494125 16984254739 16995899750 :=
  .leaf slice bounds.1

end Direct300.S1460
