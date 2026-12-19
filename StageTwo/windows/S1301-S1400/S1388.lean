import Direct300.Schedule

namespace Direct300.S1388

def slice : Slice := ⟨5193673501, 5197236893, 16145814062, 16157459070, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222712 := by decide +kernel

def plan : Schedule 5193673501 5197236893 16145814062 16157459070 :=
  .leaf slice bounds.1

end Direct300.S1388
