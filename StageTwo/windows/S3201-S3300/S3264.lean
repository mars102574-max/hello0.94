import Direct300.Schedule

namespace Direct300.S3264

def slice : Slice := ⟨11731556094, 11734983505, 37991851750, 38003496758, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214214 := by decide +kernel

def plan : Schedule 11731556094 11734983505 37991851750 38003496758 :=
  .leaf slice bounds.1

end Direct300.S3264
