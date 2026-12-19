import Direct300.Schedule

namespace Direct300.S0574

def slice : Slice := ⟨2243534933, 2247245953, 6674861069, 6686493040, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 231939 := by decide +kernel

def plan : Schedule 2243534933 2247245953 6674861069 6686493040 :=
  .leaf slice bounds.1

end Direct300.S0574
