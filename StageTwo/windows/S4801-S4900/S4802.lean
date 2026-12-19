import Direct300.Schedule

namespace Direct300.S4802

def slice : Slice := ⟨16955000849, 16958369836, 55901419382, 55913063331, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210562 := by decide +kernel

def plan : Schedule 16955000849 16958369836 55901419382 55913063331 :=
  .leaf slice bounds.1

end Direct300.S4802
