import Direct300.Schedule

namespace Direct300.S7795

def slice : Slice := ⟨26924121678, 26927420421, 90751759952, 90763403900, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206172 := by decide +kernel

def plan : Schedule 26924121678 26927420421 90751759952 90763403900 :=
  .leaf slice bounds.1

end Direct300.S7795
