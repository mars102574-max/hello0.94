import Direct300.Schedule

namespace Direct300.S4119

def slice : Slice := ⟨14646303907, 14649696063, 47948334809, 47959979821, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212010 := by decide +kernel

def plan : Schedule 14646303907 14649696063 47948334809 47959979821 :=
  .leaf slice bounds.1

end Direct300.S4119
