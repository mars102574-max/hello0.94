import Direct300.Schedule

namespace Direct300.S5445

def slice : Slice := ⟨19115185666, 19118536153, 63388478848, 63400122799, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209406 := by decide +kernel

def plan : Schedule 19115185666 19118536153 63388478848 63400122799 :=
  .leaf slice bounds.1

end Direct300.S5445
