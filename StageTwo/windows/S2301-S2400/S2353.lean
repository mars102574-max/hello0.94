import Direct300.Schedule

namespace Direct300.S2353

def slice : Slice := ⟨8587380176, 8590858411, 27383248160, 27394893169, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217390 := by decide +kernel

def plan : Schedule 8587380176 8590858411 27383248160 27394893169 :=
  .leaf slice bounds.1

end Direct300.S2353
