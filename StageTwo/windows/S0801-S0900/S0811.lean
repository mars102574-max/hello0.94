import Direct300.Schedule

namespace Direct300.S0811

def slice : Slice := ⟨3115418978, 3119069192, 9431637868, 9443269838, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228139 := by decide +kernel

def plan : Schedule 3115418978 3119069192 9431637868 9443269838 :=
  .leaf slice bounds.1

end Direct300.S0811
