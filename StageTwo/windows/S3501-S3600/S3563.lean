import Direct300.Schedule

namespace Direct300.S3563

def slice : Slice := ⟨12754328854, 12757742899, 41473709570, 41485354577, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213378 := by decide +kernel

def plan : Schedule 12754328854 12757742899 41473709570 41485354577 :=
  .leaf slice bounds.1

end Direct300.S3563
