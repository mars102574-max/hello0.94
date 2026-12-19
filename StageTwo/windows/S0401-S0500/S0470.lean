import Direct300.Schedule

namespace Direct300.S0470

def slice : Slice := ⟨1855763524, 1859510612, 5465136230, 5476768197, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 234193 := by decide +kernel

def plan : Schedule 1855763524 1859510612 5465136230 5476768197 :=
  .leaf slice bounds.1

end Direct300.S0470
