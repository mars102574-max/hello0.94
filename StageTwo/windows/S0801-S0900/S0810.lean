import Direct300.Schedule

namespace Direct300.S0810

def slice : Slice := ⟨3111768550, 3115418978, 9420005898, 9431637868, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228152 := by decide +kernel

def plan : Schedule 3111768550 3115418978 9420005898 9431637868 :=
  .leaf slice bounds.1

end Direct300.S0810
