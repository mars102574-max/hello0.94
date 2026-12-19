import Direct300.Schedule

namespace Direct300.S0820

def slice : Slice := ⟨3148263249, 3151911553, 9536325596, 9547957564, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228019 := by decide +kernel

def plan : Schedule 3148263249 3151911553 9536325596 9547957564 :=
  .leaf slice bounds.1

end Direct300.S0820
