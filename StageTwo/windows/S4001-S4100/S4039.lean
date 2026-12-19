import Direct300.Schedule

namespace Direct300.S4039

def slice : Slice := ⟨14374812622, 14378207723, 47016734055, 47028379066, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212194 := by decide +kernel

def plan : Schedule 14374812622 14378207723 47016734055 47028379066 :=
  .leaf slice bounds.1

end Direct300.S4039
