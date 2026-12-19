import Direct300.Schedule

namespace Direct300.S3520

def slice : Slice := ⟨12607484384, 12610900275, 40972974164, 40984619173, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213494 := by decide +kernel

def plan : Schedule 12607484384 12610900275 40972974164 40984619173 :=
  .leaf slice bounds.1

end Direct300.S3520
