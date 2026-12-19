import Direct300.Schedule

namespace Direct300.S9031

def slice : Slice := ⟨30988197553, 30991475519, 105143681417, 105155325366, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204873 := by decide +kernel

def plan : Schedule 30988197553 30991475519 105143681417 105155325366 :=
  .leaf slice bounds.1

end Direct300.S9031
