import Direct300.Schedule

namespace Direct300.S5189

def slice : Slice := ⟨18256560964, 18259918517, 60407627801, 60419271751, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209848 := by decide +kernel

def plan : Schedule 18256560964 18259918517 60407627801 60419271751 :=
  .leaf slice bounds.1

end Direct300.S5189
