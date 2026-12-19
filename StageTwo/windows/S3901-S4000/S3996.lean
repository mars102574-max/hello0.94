import Direct300.Schedule

namespace Direct300.S3996

def slice : Slice := ⟨14228787980, 14232184689, 46515998652, 46527643660, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212295 := by decide +kernel

def plan : Schedule 14228787980 14232184689 46515998652 46527643660 :=
  .leaf slice bounds.1

end Direct300.S3996
