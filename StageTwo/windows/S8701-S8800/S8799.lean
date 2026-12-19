import Direct300.Schedule

namespace Direct300.S8799

def slice : Slice := ⟨30227285485, 30230567107, 102442285156, 102453929106, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205102 := by decide +kernel

def plan : Schedule 30227285485 30230567107 102442285156 102453929106 :=
  .leaf slice bounds.1

end Direct300.S8799
