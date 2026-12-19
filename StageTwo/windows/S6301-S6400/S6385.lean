import Direct300.Schedule

namespace Direct300.S6385

def slice : Slice := ⟨22253455343, 22256782668, 74333791290, 74345435240, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207958 := by decide +kernel

def plan : Schedule 22253455343 22256782668 74333791290 74345435240 :=
  .leaf slice bounds.1

end Direct300.S6385
