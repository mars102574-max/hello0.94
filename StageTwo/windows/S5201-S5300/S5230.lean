import Direct300.Schedule

namespace Direct300.S5230

def slice : Slice := ⟨18394197457, 18397553853, 60885029727, 60896673677, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209775 := by decide +kernel

def plan : Schedule 18394197457 18397553853 60885029727 60896673677 :=
  .leaf slice bounds.1

end Direct300.S5230
