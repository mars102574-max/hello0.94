import Direct300.Schedule

namespace Direct300.S5183

def slice : Slice := ⟨18236415052, 18239772775, 60337764103, 60349408053, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209858 := by decide +kernel

def plan : Schedule 18236415052 18239772775 60337764103 60349408053 :=
  .leaf slice bounds.1

end Direct300.S5183
