import Direct300.Schedule

namespace Direct300.S3778

def slice : Slice := ⟨13487388554, 13490793721, 43977386597, 43989031605, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212823 := by decide +kernel

def plan : Schedule 13487388554 13490793721 43977386597 43989031605 :=
  .leaf slice bounds.1

end Direct300.S3778
