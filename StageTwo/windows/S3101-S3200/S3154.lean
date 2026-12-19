import Direct300.Schedule

namespace Direct300.S3154

def slice : Slice := ⟨11354250945, 11357683612, 36710900711, 36722545720, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214542 := by decide +kernel

def plan : Schedule 11354250945 11357683612 36710900711 36722545720 :=
  .leaf slice bounds.1

end Direct300.S3154
