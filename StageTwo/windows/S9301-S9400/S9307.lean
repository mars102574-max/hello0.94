import Direct300.Schedule

namespace Direct300.S9307

def slice : Slice := ⟨31892333144, 31895606893, 108357411453, 108369055404, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204610 := by decide +kernel

def plan : Schedule 31892333144 31895606893 108357411453 108369055404 :=
  .leaf slice bounds.1

end Direct300.S9307
