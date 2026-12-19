import Direct300.Schedule

namespace Direct300.S4176

def slice : Slice := ⟨14839598935, 14842989030, 48612100349, 48623745358, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211881 := by decide +kernel

def plan : Schedule 14839598935 14842989030 48612100349 48623745358 :=
  .leaf slice bounds.1

end Direct300.S4176
