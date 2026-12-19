import Direct300.Schedule

namespace Direct300.S9049

def slice : Slice := ⟨31047198575, 31050476262, 105353272508, 105364916457, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204856 := by decide +kernel

def plan : Schedule 31047198575 31050476262 105353272508 105364916457 :=
  .leaf slice bounds.1

end Direct300.S9049
