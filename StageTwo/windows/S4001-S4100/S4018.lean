import Direct300.Schedule

namespace Direct300.S4018

def slice : Slice := ⟨14303506907, 14306902791, 46772188859, 46783833870, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212243 := by decide +kernel

def plan : Schedule 14303506907 14306902791 46772188859 46783833870 :=
  .leaf slice bounds.1

end Direct300.S4018
