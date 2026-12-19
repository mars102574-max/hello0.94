import Direct300.Schedule

namespace Direct300.S3391

def slice : Slice := ⟨12166467275, 12169888853, 39470767948, 39482412957, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213849 := by decide +kernel

def plan : Schedule 12166467275 12169888853 39470767948 39482412957 :=
  .leaf slice bounds.1

end Direct300.S3391
