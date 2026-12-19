import Direct300.Schedule

namespace Direct300.S7584

def slice : Slice := ⟨26227675197, 26230977843, 88294886628, 88306530577, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206416 := by decide +kernel

def plan : Schedule 26227675197 26230977843 88294886628 88306530577 :=
  .leaf slice bounds.1

end Direct300.S7584
