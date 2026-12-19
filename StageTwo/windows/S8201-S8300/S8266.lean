import Direct300.Schedule

namespace Direct300.S8266

def slice : Slice := ⟨28475855605, 28479146035, 96236060124, 96247704071, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205652 := by decide +kernel

def plan : Schedule 28475855605 28479146035 96236060124 96247704071 :=
  .leaf slice bounds.1

end Direct300.S8266
