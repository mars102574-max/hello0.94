import Direct300.Schedule

namespace Direct300.S4862

def slice : Slice := ⟨17157085751, 17160452901, 56600056345, 56611700294, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210447 := by decide +kernel

def plan : Schedule 17157085751 17160452901 56600056345 56611700294 :=
  .leaf slice bounds.1

end Direct300.S4862
