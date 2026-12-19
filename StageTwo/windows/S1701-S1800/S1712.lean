import Direct300.Schedule

namespace Direct300.S1712

def slice : Slice := ⟨6342455916, 6345984975, 19918797118, 19930442126, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220567 := by decide +kernel

def plan : Schedule 6342455916 6345984975 19918797118 19930442126 :=
  .leaf slice bounds.1

end Direct300.S1712
