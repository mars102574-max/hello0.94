import Direct300.Schedule

namespace Direct300.S9090

def slice : Slice := ⟨31181571058, 31184848111, 105830674433, 105842318382, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204816 := by decide +kernel

def plan : Schedule 31181571058 31184848111 105830674433 105842318382 :=
  .leaf slice bounds.1

end Direct300.S9090
