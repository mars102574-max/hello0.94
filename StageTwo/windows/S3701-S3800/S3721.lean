import Direct300.Schedule

namespace Direct300.S3721

def slice : Slice := ⟨13293227515, 13296634981, 43313621059, 43325266067, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212967 := by decide +kernel

def plan : Schedule 13293227515 13296634981 43313621059 43325266067 :=
  .leaf slice bounds.1

end Direct300.S3721
