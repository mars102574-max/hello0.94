import Direct300.Schedule

namespace Direct300.S3265

def slice : Slice := ⟨11734983505, 11738410870, 38003496758, 38015141769, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214211 := by decide +kernel

def plan : Schedule 11734983505 11738410870 38003496758 38015141769 :=
  .leaf slice bounds.1

end Direct300.S3265
