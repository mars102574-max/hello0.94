import Direct300.Schedule

namespace Direct300.S0151

def slice : Slice := ⟨630321518, 634293393, 1747940825, 1759589339, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 248243 := by decide +kernel

def plan : Schedule 630321518 634293393 1747940825 1759589339 :=
  .leaf slice bounds.1

end Direct300.S0151
