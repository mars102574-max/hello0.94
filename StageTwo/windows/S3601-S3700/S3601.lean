import Direct300.Schedule

namespace Direct300.S3601

def slice : Slice := ⟨12884032724, 12887445159, 41916219927, 41927864937, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213278 := by decide +kernel

def plan : Schedule 12884032724 12887445159 41916219927 41927864937 :=
  .leaf slice bounds.1

end Direct300.S3601
