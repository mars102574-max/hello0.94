import Direct300.Schedule

namespace Direct300.S0816

def slice : Slice := ⟨3133667918, 3137317068, 9489797717, 9501429685, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228072 := by decide +kernel

def plan : Schedule 3133667918 3137317068 9489797717 9501429685 :=
  .leaf slice bounds.1

end Direct300.S0816
