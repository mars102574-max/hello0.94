import Direct300.Schedule

namespace Direct300.S7731

def slice : Slice := ⟨26712964080, 26716263995, 90006547190, 90018191139, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206245 := by decide +kernel

def plan : Schedule 26712964080 26716263995 90006547190 90018191139 :=
  .leaf slice bounds.1

end Direct300.S7731
