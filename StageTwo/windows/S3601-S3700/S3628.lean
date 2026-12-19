import Direct300.Schedule

namespace Direct300.S3628

def slice : Slice := ⟨12976153706, 12979565007, 42230635181, 42242280190, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213207 := by decide +kernel

def plan : Schedule 12976153706 12979565007 42230635181 42242280190 :=
  .leaf slice bounds.1

end Direct300.S3628
