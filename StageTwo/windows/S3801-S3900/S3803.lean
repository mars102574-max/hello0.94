import Direct300.Schedule

namespace Direct300.S3803

def slice : Slice := ⟨13572505766, 13575909937, 44268511831, 44280156841, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212761 := by decide +kernel

def plan : Schedule 13572505766 13575909937 44268511831 44280156841 :=
  .leaf slice bounds.1

end Direct300.S3803
