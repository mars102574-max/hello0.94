import Direct300.Schedule

namespace Direct300.S5539

def slice : Slice := ⟨19430014594, 19433362576, 64483010094, 64494654043, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209249 := by decide +kernel

def plan : Schedule 19430014594 19433362576 64483010094 64494654043 :=
  .leaf slice bounds.1

end Direct300.S5539
