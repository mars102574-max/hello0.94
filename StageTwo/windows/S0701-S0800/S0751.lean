import Direct300.Schedule

namespace Direct300.S0751

def slice : Slice := ⟨2896004427, 2899667995, 8733719693, 8745351661, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228973 := by decide +kernel

def plan : Schedule 2896004427 2899667995 8733719693 8745351661 :=
  .leaf slice bounds.1

end Direct300.S0751
