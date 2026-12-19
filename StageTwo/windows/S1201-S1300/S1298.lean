import Direct300.Schedule

namespace Direct300.S1298

def slice : Slice := ⟨4872468799, 4876043301, 15097763212, 15109408222, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223407 := by decide +kernel

def plan : Schedule 4872468799 4876043301 15097763212 15109408222 :=
  .leaf slice bounds.1

end Direct300.S1298
