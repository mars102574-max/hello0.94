import Direct300.Schedule

namespace Direct300.S3252

def slice : Slice := ⟨11690423494, 11693851469, 37852111638, 37863756645, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214249 := by decide +kernel

def plan : Schedule 11690423494 11693851469 37852111638 37863756645 :=
  .leaf slice bounds.1

end Direct300.S3252
