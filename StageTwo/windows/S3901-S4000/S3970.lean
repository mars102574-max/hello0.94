import Direct300.Schedule

namespace Direct300.S3970

def slice : Slice := ⟨14140460295, 14143857986, 46213228407, 46224873415, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212356 := by decide +kernel

def plan : Schedule 14140460295 14143857986 46213228407 46224873415 :=
  .leaf slice bounds.1

end Direct300.S3970
