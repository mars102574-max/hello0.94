import Direct300.Schedule

namespace Direct300.S3027

def slice : Slice := ⟨10917900632, 10921339620, 35231984516, 35243629524, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214937 := by decide +kernel

def plan : Schedule 10917900632 10921339620 35231984516 35243629524 :=
  .leaf slice bounds.1

end Direct300.S3027
