import Direct300.Schedule

namespace Direct300.S7004

def slice : Slice := ⟨24308886493, 24312200504, 81541395970, 81553039921, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207126 := by decide +kernel

def plan : Schedule 24308886493 24312200504 81541395970 81553039921 :=
  .leaf slice bounds.1

end Direct300.S7004
