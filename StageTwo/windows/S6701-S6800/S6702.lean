import Direct300.Schedule

namespace Direct300.S6702

def slice : Slice := ⟨23307104010, 23310424349, 78024923253, 78036567199, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207522 := by decide +kernel

def plan : Schedule 23307104010 23310424349 78024923253 78036567199 :=
  .leaf slice bounds.1

end Direct300.S6702
