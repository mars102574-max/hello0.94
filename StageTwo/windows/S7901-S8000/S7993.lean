import Direct300.Schedule

namespace Direct300.S7993

def slice : Slice := ⟨27576920713, 27580215897, 93057261936, 93068905884, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205949 := by decide +kernel

def plan : Schedule 27576920713 27580215897 93057261936 93068905884 :=
  .leaf slice bounds.1

end Direct300.S7993
