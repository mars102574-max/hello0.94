import Direct300.Schedule

namespace Direct300.S3865

def slice : Slice := ⟨13783489688, 13786891418, 44990502415, 45002147424, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212609 := by decide +kernel

def plan : Schedule 13783489688 13786891418 44990502415 45002147424 :=
  .leaf slice bounds.1

end Direct300.S3865
