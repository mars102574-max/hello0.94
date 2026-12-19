import Direct300.Schedule

namespace Direct300.S0171

def slice : Slice := ⟨709513205, 713459812, 1980911096, 1992559611, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 246663 := by decide +kernel

def plan : Schedule 709513205 713459812 1980911096 1992559611 :=
  .leaf slice bounds.1

end Direct300.S0171
