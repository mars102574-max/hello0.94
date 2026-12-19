import Direct300.Schedule

namespace Direct300.S3929

def slice : Slice := ⟨14001122186, 14004521440, 45735783020, 45747428029, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212454 := by decide +kernel

def plan : Schedule 14001122186 14004521440 45735783020 45747428029 :=
  .leaf slice bounds.1

end Direct300.S3929
