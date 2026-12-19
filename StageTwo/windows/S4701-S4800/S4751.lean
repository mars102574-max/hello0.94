import Direct300.Schedule

namespace Direct300.S4751

def slice : Slice := ⟨16783141484, 16786512052, 55307577960, 55319221909, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210661 := by decide +kernel

def plan : Schedule 16783141484 16786512052 55307577960 55319221909 :=
  .leaf slice bounds.1

end Direct300.S4751
