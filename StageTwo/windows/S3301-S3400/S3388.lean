import Direct300.Schedule

namespace Direct300.S3388

def slice : Slice := ⟨12156202271, 12159623984, 39435832919, 39447477929, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213858 := by decide +kernel

def plan : Schedule 12156202271 12159623984 39435832919 39447477929 :=
  .leaf slice bounds.1

end Direct300.S3388
