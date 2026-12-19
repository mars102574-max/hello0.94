import Direct300.Schedule

namespace Direct300.S5548

def slice : Slice := ⟨19460145484, 19463493229, 64587805638, 64599449587, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209235 := by decide +kernel

def plan : Schedule 19460145484 19463493229 64587805638 64599449587 :=
  .leaf slice bounds.1

end Direct300.S5548
