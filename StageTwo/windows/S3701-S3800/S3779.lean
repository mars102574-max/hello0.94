import Direct300.Schedule

namespace Direct300.S3779

def slice : Slice := ⟨13490793721, 13494198849, 43989031605, 44000676616, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212821 := by decide +kernel

def plan : Schedule 13490793721 13494198849 43989031605 44000676616 :=
  .leaf slice bounds.1

end Direct300.S3779
