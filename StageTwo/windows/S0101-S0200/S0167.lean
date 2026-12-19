import Direct300.Schedule

namespace Direct300.S0167

def slice : Slice := ⟨693714860, 697666250, 1934317043, 1945965557, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 246962 := by decide +kernel

def plan : Schedule 693714860 697666250 1934317043 1945965557 :=
  .leaf slice bounds.1

end Direct300.S0167
