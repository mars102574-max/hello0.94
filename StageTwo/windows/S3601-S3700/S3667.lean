import Direct300.Schedule

namespace Direct300.S3667

def slice : Slice := ⟨13109163598, 13112573279, 42684790549, 42696435560, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213106 := by decide +kernel

def plan : Schedule 13109163598 13112573279 42684790549 42696435560 :=
  .leaf slice bounds.1

end Direct300.S3667
