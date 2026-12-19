import Direct300.Schedule

namespace Direct300.S2992

def slice : Slice := ⟨10797503818, 10800944600, 34824409184, 34836054194, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215049 := by decide +kernel

def plan : Schedule 10797503818 10800944600 34824409184 34836054194 :=
  .leaf slice bounds.1

end Direct300.S2992
