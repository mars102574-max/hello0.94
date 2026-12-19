import Direct300.Schedule

namespace Direct300.S7208

def slice : Slice := ⟨24984525346, 24987835247, 83916761651, 83928405601, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206869 := by decide +kernel

def plan : Schedule 24984525346 24987835247 83916761651 83928405601 :=
  .leaf slice bounds.1

end Direct300.S7208
