import Direct300.Schedule

namespace Direct300.S0794

def slice : Slice := ⟨3053332417, 3056986302, 9233894386, 9245526355, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228368 := by decide +kernel

def plan : Schedule 3053332417 3056986302 9233894386 9245526355 :=
  .leaf slice bounds.1

end Direct300.S0794
