import Direct300.Schedule

namespace Direct300.S6118

def slice : Slice := ⟨21364237575, 21367571082, 71224856798, 71236500748, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208345 := by decide +kernel

def plan : Schedule 21364237575 21367571082 71224856798 71236500748 :=
  .leaf slice bounds.1

end Direct300.S6118
