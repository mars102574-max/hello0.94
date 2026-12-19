import Direct300.Schedule

namespace Direct300.S0192

def slice : Slice := ⟨792154313, 796077675, 2225529880, 2237178395, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 245211 := by decide +kernel

def plan : Schedule 792154313 796077675 2225529880 2237178395 :=
  .leaf slice bounds.1

end Direct300.S0192
