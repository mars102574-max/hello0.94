import Direct300.Schedule

namespace Direct300.S3365

def slice : Slice := ⟨12077490410, 12080913163, 39167997701, 39179642711, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213923 := by decide +kernel

def plan : Schedule 12077490410 12080913163 39167997701 39179642711 :=
  .leaf slice bounds.1

end Direct300.S3365
