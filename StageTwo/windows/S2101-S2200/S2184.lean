import Direct300.Schedule

namespace Direct300.S2184

def slice : Slice := ⟨7998570452, 8002060469, 25415241568, 25426886577, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218127 := by decide +kernel

def plan : Schedule 7998570452 8002060469 25415241568 25426886577 :=
  .leaf slice bounds.1

end Direct300.S2184
