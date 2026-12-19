import Direct300.Schedule

namespace Direct300.S3435

def slice : Slice := ⟨12316974340, 12320393952, 39983148361, 39994793370, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213726 := by decide +kernel

def plan : Schedule 12316974340 12320393952 39983148361 39994793370 :=
  .leaf slice bounds.1

end Direct300.S3435
