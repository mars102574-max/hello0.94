import Direct300.Schedule

namespace Direct300.S3899

def slice : Slice := ⟨13899126678, 13902527088, 45386432736, 45398077748, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212526 := by decide +kernel

def plan : Schedule 13899126678 13902527088 45386432736 45398077748 :=
  .leaf slice bounds.1

end Direct300.S3899
