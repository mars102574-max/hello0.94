import Direct300.Schedule

namespace Direct300.S9137

def slice : Slice := ⟨31335575912, 31338852242, 106377940057, 106389584006, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204771 := by decide +kernel

def plan : Schedule 31335575912 31338852242 106377940057 106389584006 :=
  .leaf slice bounds.1

end Direct300.S9137
