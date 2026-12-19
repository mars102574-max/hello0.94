import Direct300.Schedule

namespace Direct300.S7590

def slice : Slice := ⟨26247490790, 26250793324, 88364750321, 88376394275, 11643954⟩

theorem bounds : slice.Valid ∧ slice.pages = 206409 := by decide +kernel

def plan : Schedule 26247490790 26250793324 88364750321 88376394275 :=
  .leaf slice bounds.1

end Direct300.S7590
