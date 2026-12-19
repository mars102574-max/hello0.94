import Direct300.Schedule

namespace Direct300.S0760

def slice : Slice := ⟨2928968219, 2932629711, 8838407418, 8850039386, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228844 := by decide +kernel

def plan : Schedule 2928968219 2932629711 8838407418 8850039386 :=
  .leaf slice bounds.1

end Direct300.S0760
