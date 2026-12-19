import Direct300.Schedule

namespace Direct300.S3720

def slice : Slice := ⟨13289820007, 13293227515, 43301976048, 43313621059, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212970 := by decide +kernel

def plan : Schedule 13289820007 13293227515 43301976048 43313621059 :=
  .leaf slice bounds.1

end Direct300.S3720
