import Direct300.Schedule

namespace Direct300.S0020

def slice : Slice := ⟨90781117, 95231974, 223747035, 235442468, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 278179 := by decide +kernel

def plan : Schedule 90781117 95231974 223747035 235442468 :=
  .leaf slice bounds.1

end Direct300.S0020
