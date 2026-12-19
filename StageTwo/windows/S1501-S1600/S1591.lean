import Direct300.Schedule

namespace Direct300.S1591

def slice : Slice := ⟨5914722138, 5918263119, 18509750976, 18521395986, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221312 := by decide +kernel

def plan : Schedule 5914722138 5918263119 18509750976 18521395986 :=
  .leaf slice bounds.1

end Direct300.S1591
