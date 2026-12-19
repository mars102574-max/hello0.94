import Direct300.Schedule

namespace Direct300.S3496

def slice : Slice := ⟨12525490007, 12528906939, 40693493936, 40705138946, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213559 := by decide +kernel

def plan : Schedule 12525490007 12528906939 40693493936 40705138946 :=
  .leaf slice bounds.1

end Direct300.S3496
