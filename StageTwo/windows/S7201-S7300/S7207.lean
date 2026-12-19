import Direct300.Schedule

namespace Direct300.S7207

def slice : Slice := ⟨24981215425, 24984525346, 83905117700, 83916761651, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206871 := by decide +kernel

def plan : Schedule 24981215425 24984525346 83905117700 83916761651 :=
  .leaf slice bounds.1

end Direct300.S7207
