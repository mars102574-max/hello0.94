import Direct300.Schedule

namespace Direct300.S9166

def slice : Slice := ⟨31430583265, 31433859151, 106715614586, 106727258535, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204743 := by decide +kernel

def plan : Schedule 31430583265 31433859151 106715614586 106727258535 :=
  .leaf slice bounds.1

end Direct300.S9166
