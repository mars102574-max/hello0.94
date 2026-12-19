import Direct300.Schedule

namespace Direct300.S8151

def slice : Slice := ⟨28097341441, 28100633853, 94897005940, 94908649889, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205776 := by decide +kernel

def plan : Schedule 28097341441 28100633853 94897005940 94908649889 :=
  .leaf slice bounds.1

end Direct300.S8151
