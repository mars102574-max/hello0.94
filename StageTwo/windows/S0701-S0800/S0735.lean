import Direct300.Schedule

namespace Direct300.S0735

def slice : Slice := ⟨2837355500, 2841022828, 8547608177, 8559240149, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 229208 := by decide +kernel

def plan : Schedule 2837355500 2841022828 8547608177 8559240149 :=
  .leaf slice bounds.1

end Direct300.S0735
