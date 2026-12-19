import Direct300.Schedule

namespace Direct300.S3516

def slice : Slice := ⟨12593820388, 12597236452, 40926394126, 40938039136, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213504 := by decide +kernel

def plan : Schedule 12593820388 12597236452 40926394126 40938039136 :=
  .leaf slice bounds.1

end Direct300.S3516
