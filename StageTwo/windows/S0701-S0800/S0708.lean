import Direct300.Schedule

namespace Direct300.S0708

def slice : Slice := ⟨2738246572, 2741920449, 8233544998, 8245176966, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229618 := by decide +kernel

def plan : Schedule 2738246572 2741920449 8233544998 8245176966 :=
  .leaf slice bounds.1

end Direct300.S0708
