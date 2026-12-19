import Direct300.Schedule

namespace Direct300.S3021

def slice : Slice := ⟨10897265629, 10900704924, 35162114457, 35173759468, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214956 := by decide +kernel

def plan : Schedule 10897265629 10900704924 35162114457 35173759468 :=
  .leaf slice bounds.1

end Direct300.S3021
