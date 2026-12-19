import Direct300.Schedule

namespace Direct300.S7163

def slice : Slice := ⟨24835559234, 24838870031, 83392783927, 83404427878, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206925 := by decide +kernel

def plan : Schedule 24835559234 24838870031 83392783927 83404427878 :=
  .leaf slice bounds.1

end Direct300.S7163
