import Direct300.Schedule

namespace Direct300.S3028

def slice : Slice := ⟨10921339620, 10924778558, 35243629524, 35255274534, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214934 := by decide +kernel

def plan : Schedule 10921339620 10924778558 35243629524 35255274534 :=
  .leaf slice bounds.1

end Direct300.S3028
