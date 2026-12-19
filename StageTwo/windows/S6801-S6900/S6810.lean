import Direct300.Schedule

namespace Direct300.S6810

def slice : Slice := ⟨23665577392, 23668895434, 79282469786, 79294113737, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207378 := by decide +kernel

def plan : Schedule 23665577392 23668895434 79282469786 79294113737 :=
  .leaf slice bounds.1

end Direct300.S6810
