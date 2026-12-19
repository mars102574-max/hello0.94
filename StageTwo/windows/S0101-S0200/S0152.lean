import Direct300.Schedule

namespace Direct300.S0152

def slice : Slice := ⟨634293393, 638263919, 1759589339, 1771237854, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 248158 := by decide +kernel

def plan : Schedule 634293393 638263919 1759589339 1771237854 :=
  .leaf slice bounds.1

end Direct300.S0152
