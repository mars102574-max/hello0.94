import Direct300.Schedule

namespace Direct300.S0062

def slice : Slice := ⟨270516888, 274609428, 713749493, 725203768, 11454275⟩

theorem bounds : slice.Valid ∧ slice.pages = 255784 := by decide +kernel

def plan : Schedule 270516888 274609428 713749493 725203768 :=
  .leaf slice bounds.1

end Direct300.S0062
