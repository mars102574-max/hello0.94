import Direct300.Schedule

namespace Direct300.S3447

def slice : Slice := ⟨12358006762, 12361425842, 40122888476, 40134533483, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213693 := by decide +kernel

def plan : Schedule 12358006762 12361425842 40122888476 40134533483 :=
  .leaf slice bounds.1

end Direct300.S3447
