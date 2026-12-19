import Direct300.Schedule

namespace Direct300.S3364

def slice : Slice := ⟨12074067612, 12077490410, 39156352692, 39167997701, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213925 := by decide +kernel

def plan : Schedule 12074067612 12077490410 39156352692 39167997701 :=
  .leaf slice bounds.1

end Direct300.S3364
