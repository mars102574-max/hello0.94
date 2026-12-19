import Direct300.Schedule

namespace Direct300.S6136

def slice : Slice := ⟨21424237076, 21427570157, 71434447887, 71446091836, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208318 := by decide +kernel

def plan : Schedule 21424237076 21427570157 71434447887 71446091836 :=
  .leaf slice bounds.1

end Direct300.S6136
