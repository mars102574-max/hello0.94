import Direct300.Schedule

namespace Direct300.S9120

def slice : Slice := ⟨31279875950, 31283152541, 106179992915, 106191636863, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204787 := by decide +kernel

def plan : Schedule 31279875950 31283152541 106179992915 106191636863 :=
  .leaf slice bounds.1

end Direct300.S9120
