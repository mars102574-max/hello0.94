import Direct300.Schedule

namespace Direct300.S6703

def slice : Slice := ⟨23310424349, 23313744668, 78036567199, 78048211152, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207520 := by decide +kernel

def plan : Schedule 23310424349 23313744668 78036567199 78048211152 :=
  .leaf slice bounds.1

end Direct300.S6703
