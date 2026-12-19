import Direct300.Schedule

namespace Direct300.S3318

def slice : Slice := ⟨11916569594, 11919994495, 38620682259, 38632327268, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214057 := by decide +kernel

def plan : Schedule 11916569594 11919994495 38620682259 38632327268 :=
  .leaf slice bounds.1

end Direct300.S3318
