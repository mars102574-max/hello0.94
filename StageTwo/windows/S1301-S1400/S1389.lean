import Direct300.Schedule

namespace Direct300.S1389

def slice : Slice := ⟨5197236893, 5200800167, 16157459070, 16169104081, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222705 := by decide +kernel

def plan : Schedule 5197236893 5200800167 16157459070 16169104081 :=
  .leaf slice bounds.1

end Direct300.S1389
