import Direct300.Schedule

namespace Direct300.S3731

def slice : Slice := ⟨13327300352, 13330707413, 43430071153, 43441716163, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212942 := by decide +kernel

def plan : Schedule 13327300352 13330707413 43430071153 43441716163 :=
  .leaf slice bounds.1

end Direct300.S3731
