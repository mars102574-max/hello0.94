import Direct300.Schedule

namespace Direct300.S4706

def slice : Slice := ⟨16631433536, 16634805514, 54783600238, 54795244186, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210749 := by decide +kernel

def plan : Schedule 16631433536 16634805514 54783600238 54795244186 :=
  .leaf slice bounds.1

end Direct300.S4706
