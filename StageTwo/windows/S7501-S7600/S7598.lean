import Direct300.Schedule

namespace Direct300.S7598

def slice : Slice := ⟨26273910531, 26277212915, 88457901917, 88469545870, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206399 := by decide +kernel

def plan : Schedule 26273910531 26277212915 88457901917 88469545870 :=
  .leaf slice bounds.1

end Direct300.S7598
