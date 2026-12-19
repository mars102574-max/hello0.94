import Direct300.Schedule

namespace Direct300.S8910

def slice : Slice := ⟨30591448381, 30594728241, 103734763540, 103746407489, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204992 := by decide +kernel

def plan : Schedule 30591448381 30594728241 103734763540 103746407489 :=
  .leaf slice bounds.1

end Direct300.S8910
