import Direct300.Schedule

namespace Direct300.S7516

def slice : Slice := ⟨26003051096, 26006355025, 87503098067, 87514742017, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206496 := by decide +kernel

def plan : Schedule 26003051096 26006355025 87503098067 87514742017 :=
  .leaf slice bounds.1

end Direct300.S7516
