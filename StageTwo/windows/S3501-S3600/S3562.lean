import Direct300.Schedule

namespace Direct300.S3562

def slice : Slice := ⟨12750914766, 12754328854, 41462064561, 41473709570, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213381 := by decide +kernel

def plan : Schedule 12750914766 12754328854 41462064561 41473709570 :=
  .leaf slice bounds.1

end Direct300.S3562
