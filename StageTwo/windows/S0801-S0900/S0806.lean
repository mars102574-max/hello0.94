import Direct300.Schedule

namespace Direct300.S0806

def slice : Slice := ⟨3097164697, 3100815982, 9373478020, 9385109989, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228206 := by decide +kernel

def plan : Schedule 3097164697 3100815982 9373478020 9385109989 :=
  .leaf slice bounds.1

end Direct300.S0806
