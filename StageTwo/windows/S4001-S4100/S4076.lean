import Direct300.Schedule

namespace Direct300.S4076

def slice : Slice := ⟨14500406634, 14503800365, 47447599405, 47459244416, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212109 := by decide +kernel

def plan : Schedule 14500406634 14503800365 47447599405 47459244416 :=
  .leaf slice bounds.1

end Direct300.S4076
