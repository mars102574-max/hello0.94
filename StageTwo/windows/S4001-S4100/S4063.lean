import Direct300.Schedule

namespace Direct300.S4063

def slice : Slice := ⟨14456284781, 14459678992, 47296214281, 47307859294, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212139 := by decide +kernel

def plan : Schedule 14456284781 14459678992 47296214281 47307859294 :=
  .leaf slice bounds.1

end Direct300.S4063
