import Direct300.Schedule

namespace Direct300.S0328

def slice : Slice := ⟨1318535332, 1322358442, 3811302588, 3822962857, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 238945 := by decide +kernel

def plan : Schedule 1318535332 1322358442 3811302588 3822962857 :=
  .leaf slice bounds.1

end Direct300.S0328
