import Direct300.Schedule

namespace Direct300.S0776

def slice : Slice := ⟨2987524801, 2991182668, 9024518934, 9036150902, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228617 := by decide +kernel

def plan : Schedule 2987524801 2991182668 9024518934 9036150902 :=
  .leaf slice bounds.1

end Direct300.S0776
