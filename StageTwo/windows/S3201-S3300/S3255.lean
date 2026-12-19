import Direct300.Schedule

namespace Direct300.S3255

def slice : Slice := ⟨11700707279, 11704135113, 37887046666, 37898691675, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214240 := by decide +kernel

def plan : Schedule 11700707279 11704135113 37887046666 37898691675 :=
  .leaf slice bounds.1

end Direct300.S3255
