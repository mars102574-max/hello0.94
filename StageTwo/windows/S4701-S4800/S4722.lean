import Direct300.Schedule

namespace Direct300.S4722

def slice : Slice := ⟨16685381416, 16688752891, 54969903428, 54981547377, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210718 := by decide +kernel

def plan : Schedule 16685381416 16688752891 54969903428 54981547377 :=
  .leaf slice bounds.1

end Direct300.S4722
