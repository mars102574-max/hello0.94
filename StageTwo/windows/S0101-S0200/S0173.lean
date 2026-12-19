import Direct300.Schedule

namespace Direct300.S0173

def slice : Slice := ⟨717405241, 721349502, 2004208123, 2015856637, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 246517 := by decide +kernel

def plan : Schedule 717405241 721349502 2004208123 2015856637 :=
  .leaf slice bounds.1

end Direct300.S0173
