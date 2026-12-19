import Direct300.Schedule

namespace Direct300.S2728

def slice : Slice := ⟨9887273466, 9890728555, 31750126695, 31761771707, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215944 := by decide +kernel

def plan : Schedule 9887273466 9890728555 31750126695 31761771707 :=
  .leaf slice bounds.1

end Direct300.S2728
