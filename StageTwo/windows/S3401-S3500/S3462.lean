import Direct300.Schedule

namespace Direct300.S3462

def slice : Slice := ⟨12409288340, 12412706759, 40297563616, 40309208625, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213652 := by decide +kernel

def plan : Schedule 12409288340 12412706759 40297563616 40309208625 :=
  .leaf slice bounds.1

end Direct300.S3462
