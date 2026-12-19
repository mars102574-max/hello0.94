import Direct300.Schedule

namespace Direct300.S3802

def slice : Slice := ⟨13569101555, 13572505766, 44256866821, 44268511831, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212764 := by decide +kernel

def plan : Schedule 13569101555 13572505766 44256866821 44268511831 :=
  .leaf slice bounds.1

end Direct300.S3802
