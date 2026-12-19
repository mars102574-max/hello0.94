import Direct300.Schedule

namespace Direct300.S3623

def slice : Slice := ⟨12959096572, 12962508082, 42172410135, 42184055142, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213220 := by decide +kernel

def plan : Schedule 12959096572 12962508082 42172410135 42184055142 :=
  .leaf slice bounds.1

end Direct300.S3623
