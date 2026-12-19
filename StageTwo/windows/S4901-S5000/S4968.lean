import Direct300.Schedule

namespace Direct300.S4968

def slice : Slice := ⟨17513835730, 17517199694, 57834314983, 57845958932, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210248 := by decide +kernel

def plan : Schedule 17513835730 17517199694 57834314983 57845958932 :=
  .leaf slice bounds.1

end Direct300.S4968
