import Direct300.Schedule

namespace Direct300.S2617

def slice : Slice := ⟨9503398975, 9506860535, 30457530649, 30469175660, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216348 := by decide +kernel

def plan : Schedule 9503398975 9506860535 30457530649 30469175660 :=
  .leaf slice bounds.1

end Direct300.S2617
