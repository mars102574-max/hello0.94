import Direct300.Schedule

namespace Direct300.S3256

def slice : Slice := ⟨11704135113, 11707562900, 37898691675, 37910336684, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214237 := by decide +kernel

def plan : Schedule 11704135113 11707562900 37898691675 37910336684 :=
  .leaf slice bounds.1

end Direct300.S3256
