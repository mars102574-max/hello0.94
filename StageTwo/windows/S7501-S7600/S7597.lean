import Direct300.Schedule

namespace Direct300.S7597

def slice : Slice := ⟨26270608129, 26273910531, 88446257968, 88457901917, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206401 := by decide +kernel

def plan : Schedule 26270608129 26273910531 88446257968 88457901917 :=
  .leaf slice bounds.1

end Direct300.S7597
