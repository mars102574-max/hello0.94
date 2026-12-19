import Direct300.Schedule

namespace Direct300.S4784

def slice : Slice := ⟨16894353806, 16897723349, 55691828292, 55703472241, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210597 := by decide +kernel

def plan : Schedule 16894353806 16897723349 55691828292 55703472241 :=
  .leaf slice bounds.1

end Direct300.S4784
