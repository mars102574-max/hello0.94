import Direct300.Schedule

namespace Direct300.S7741

def slice : Slice := ⟨26745962402, 26749262133, 90122986683, 90134630633, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206234 := by decide +kernel

def plan : Schedule 26745962402 26749262133 90122986683 90134630633 :=
  .leaf slice bounds.1

end Direct300.S7741
