import Direct300.Schedule

namespace Direct300.S3956

def slice : Slice := ⟨14092888630, 14096286853, 46050198274, 46061843283, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212389 := by decide +kernel

def plan : Schedule 14092888630 14096286853 46050198274 46061843283 :=
  .leaf slice bounds.1

end Direct300.S3956
