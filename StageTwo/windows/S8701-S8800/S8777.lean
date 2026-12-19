import Direct300.Schedule

namespace Direct300.S8777

def slice : Slice := ⟨30155085760, 30158367734, 102186118267, 102197762218, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205124 := by decide +kernel

def plan : Schedule 30155085760 30158367734 102186118267 102197762218 :=
  .leaf slice bounds.1

end Direct300.S8777
