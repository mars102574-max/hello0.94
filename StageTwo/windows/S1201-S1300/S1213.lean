import Direct300.Schedule

namespace Direct300.S1213

def slice : Slice := ⟨4568156455, 4571742250, 14107937411, 14119582420, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 224113 := by decide +kernel

def plan : Schedule 4568156455 4571742250 14107937411 14119582420 :=
  .leaf slice bounds.1

end Direct300.S1213
