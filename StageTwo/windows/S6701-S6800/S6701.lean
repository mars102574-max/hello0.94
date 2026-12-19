import Direct300.Schedule

namespace Direct300.S6701

def slice : Slice := ⟨23303783648, 23307104010, 78013279301, 78024923253, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207523 := by decide +kernel

def plan : Schedule 23303783648 23307104010 78013279301 78024923253 :=
  .leaf slice bounds.1

end Direct300.S6701
