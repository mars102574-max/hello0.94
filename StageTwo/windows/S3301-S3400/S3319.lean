import Direct300.Schedule

namespace Direct300.S3319

def slice : Slice := ⟨11919994495, 11923419350, 38632327268, 38643972276, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214054 := by decide +kernel

def plan : Schedule 11919994495 11923419350 38632327268 38643972276 :=
  .leaf slice bounds.1

end Direct300.S3319
