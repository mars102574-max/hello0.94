import Direct300.Schedule

namespace Direct300.S0019

def slice : Slice := ⟨86316977, 90781117, 212051600, 223747035, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 279009 := by decide +kernel

def plan : Schedule 86316977 90781117 212051600 223747035 :=
  .leaf slice bounds.1

end Direct300.S0019
