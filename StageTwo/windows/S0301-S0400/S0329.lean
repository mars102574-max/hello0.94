import Direct300.Schedule

namespace Direct300.S0329

def slice : Slice := ⟨1322358442, 1326180974, 3822962857, 3834623121, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 238909 := by decide +kernel

def plan : Schedule 1322358442 1326180974 3822962857 3834623121 :=
  .leaf slice bounds.1

end Direct300.S0329
