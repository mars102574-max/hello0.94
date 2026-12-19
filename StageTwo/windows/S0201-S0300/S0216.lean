import Direct300.Schedule

namespace Direct300.S0216

def slice : Slice := ⟨886126899, 890030817, 2505352765, 2517013034, 11660269⟩

theorem bounds : slice.Valid ∧ slice.pages = 243995 := by decide +kernel

def plan : Schedule 886126899 890030817 2505352765 2517013034 :=
  .leaf slice bounds.1

end Direct300.S0216
