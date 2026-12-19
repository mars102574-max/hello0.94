import Direct300.Schedule

namespace Direct300.S7585

def slice : Slice := ⟨26230977843, 26234280470, 88306530577, 88318174526, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206415 := by decide +kernel

def plan : Schedule 26230977843 26234280470 88306530577 88318174526 :=
  .leaf slice bounds.1

end Direct300.S7585
