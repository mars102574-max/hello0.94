import Direct300.Schedule

namespace Direct300.S3297

def slice : Slice := ⟨11844635997, 11848061869, 38376137061, 38387782069, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214117 := by decide +kernel

def plan : Schedule 11844635997 11848061869 38376137061 38387782069 :=
  .leaf slice bounds.1

end Direct300.S3297
