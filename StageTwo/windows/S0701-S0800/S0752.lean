import Direct300.Schedule

namespace Direct300.S0752

def slice : Slice := ⟨2899667995, 2903331331, 8745351661, 8756983629, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228959 := by decide +kernel

def plan : Schedule 2899667995 2903331331 8745351661 8756983629 :=
  .leaf slice bounds.1

end Direct300.S0752
