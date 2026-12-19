import Direct300.Schedule

namespace Direct300.S3898

def slice : Slice := ⟨13895726230, 13899126678, 45374787726, 45386432736, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212528 := by decide +kernel

def plan : Schedule 13895726230 13899126678 45374787726 45386432736 :=
  .leaf slice bounds.1

end Direct300.S3898
