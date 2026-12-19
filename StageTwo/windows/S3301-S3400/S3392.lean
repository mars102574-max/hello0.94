import Direct300.Schedule

namespace Direct300.S3392

def slice : Slice := ⟨12169888853, 12173310386, 39482412957, 39494057966, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213846 := by decide +kernel

def plan : Schedule 12169888853 12173310386 39482412957 39494057966 :=
  .leaf slice bounds.1

end Direct300.S3392
