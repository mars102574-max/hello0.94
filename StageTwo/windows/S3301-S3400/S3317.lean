import Direct300.Schedule

namespace Direct300.S3317

def slice : Slice := ⟨11913144646, 11916569594, 38609037248, 38620682259, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214060 := by decide +kernel

def plan : Schedule 11913144646 11916569594 38609037248 38620682259 :=
  .leaf slice bounds.1

end Direct300.S3317
