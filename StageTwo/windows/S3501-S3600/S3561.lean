import Direct300.Schedule

namespace Direct300.S3561

def slice : Slice := ⟨12747500635, 12750914766, 41450419550, 41462064561, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213384 := by decide +kernel

def plan : Schedule 12747500635 12750914766 41450419550 41462064561 :=
  .leaf slice bounds.1

end Direct300.S3561
