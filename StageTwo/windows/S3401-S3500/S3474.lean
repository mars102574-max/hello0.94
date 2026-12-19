import Direct300.Schedule

namespace Direct300.S3474

def slice : Slice := ⟨12450306473, 12453724365, 40437303729, 40448948738, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213619 := by decide +kernel

def plan : Schedule 12450306473 12453724365 40437303729 40448948738 :=
  .leaf slice bounds.1

end Direct300.S3474
