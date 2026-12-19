import Direct300.Schedule

namespace Direct300.S3026

def slice : Slice := ⟨10914461592, 10917900632, 35220339507, 35231984516, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214940 := by decide +kernel

def plan : Schedule 10914461592 10917900632 35220339507 35231984516 :=
  .leaf slice bounds.1

end Direct300.S3026
