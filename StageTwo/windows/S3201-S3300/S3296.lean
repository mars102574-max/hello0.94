import Direct300.Schedule

namespace Direct300.S3296

def slice : Slice := ⟨11841210078, 11844635997, 38364492049, 38376137061, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214120 := by decide +kernel

def plan : Schedule 11841210078 11844635997 38364492049 38376137061 :=
  .leaf slice bounds.1

end Direct300.S3296
