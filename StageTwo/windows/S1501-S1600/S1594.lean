import Direct300.Schedule

namespace Direct300.S1594

def slice : Slice := ⟨5925344772, 5928885446, 18544686003, 18556331013, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221293 := by decide +kernel

def plan : Schedule 5925344772 5928885446 18544686003 18556331013 :=
  .leaf slice bounds.1

end Direct300.S1594
