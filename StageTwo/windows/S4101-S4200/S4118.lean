import Direct300.Schedule

namespace Direct300.S4118

def slice : Slice := ⟨14642911715, 14646303907, 47936689800, 47948334809, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212012 := by decide +kernel

def plan : Schedule 14642911715 14646303907 47936689800 47948334809 :=
  .leaf slice bounds.1

end Direct300.S4118
